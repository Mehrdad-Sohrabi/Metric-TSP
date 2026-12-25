import CloudJointReceipt
import CloudJointPaidBatch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Correctness of static reservation records for adaptive batches -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Paper.Cable Paper.Cable.Receipt Paper.Cable.ChoicesAt
set_option maxHeartbeats 1350000
set_option maxRecDepth 10200

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full} {h : ℝ}
  {s : History} {D : Dispatch} {book : Stock}
  (N : B.Network full h) (hT : Bands.Greedy L.priorityKey T)

structure CardAt (B : Batch W) (full : ∀ R, (L.localPlan R).Full)
    (j : Fin B.sites.card) (t : Card) : Prop where
  rank : t.1.1 = j.val
  plain : Good (B.leftLink full j) (L.U (B.pick j)) (B.allow j .on) (point t.1 .on)
  reverse : Good (B.rightLink full j) (L.V (B.pick j)) (B.swapAllow j .on) t.2
  left : Good (W.plan.a (B.pick j)) (L.U (B.pick j)) (B.allow j .offLeft) (point t.1 .offLeft)
  right : Good (W.plan.a (B.pick j)) (L.V (B.pick j)) (B.allow j .offRight) (point t.1 .offRight)

structure TicketAt (B : Batch W) (j : Fin B.sitesᶜ.card) (t : Receipt.Ticket) : Prop where
  rank : t.1 = j.val
  principal : L.Principal (B.keep j) →
    Names (W.plan.alt (B.keep j)) t.2.1 ∧ Side (L.C (B.keep j)) t.2.2

structure StockAt (B : Batch W) (full : ∀ R, (L.localPlan R).Full) (book : Stock) : Prop where
  rates : Tariff c book.1
  cards : ∃ t, book.2.1 = (List.finRange B.sites.card).map t ∧ ∀ j, B.CardAt full j (t j)
  tickets : ∃ t, book.2.2 = (List.finRange B.sitesᶜ.card).map t ∧ ∀ j, B.TicketAt j (t j)

theorem sold_spec {j : Fin B.sitesᶜ.card} {t : Receipt.Ticket} {r : Command}
    {A : Finset (Fin L.m)} {ext : Fin L.m → Label (n+1)}
    (cmd : CommandFor W A ext (B.keep j) r) (ok : B.TicketAt j t) :
    Names (W.row A ext (B.keep j)).swap (sold r t).1 ∧
    Side (W.row A ext (B.keep j)).C (sold r t).2 := by
  by_cases main : L.Principal (B.keep j)
  · rw [sold,ite_eq_left (cmd.principal.mpr main),Realized.row,ite_eq_left main]
    exact ok.principal main
  obtain ⟨_,sale⟩ := Market.policy_from_vectors W A ext (B.keep j) _ (cmd.secondary main)
  rw [sold,ite_eq_right (mt cmd.principal.mp main),Realized.row,ite_eq_right main]
  refine ⟨sale.swap,?_⟩
  change Side _ (unmask (Market.orderFrom r.2.2).2.2.1)
  rw [sale.principal]
  exact unmask_spec _

namespace Network
local notation "a" => Paper.Cable.read B.sites.card s
local notation "K" => Flexible.certified (N.play hT) a

theorem card_spec {p : Fin B.sites.card → Paper.Cable.Face}
    {j : Fin B.sites.card} {t : Card}
    (ok : N.AnchorsAt a p) (row : B.CardAt full j t) :
    Good ((K).tests.edge j) ((K).tests.U j) ((K).tests.S j)
      (Receipt.other s ((List.finRange B.sites.card).map p) t) := by
  have idx : ((List.finRange B.sites.card).map p).getD t.1.1 default = p j := by
    simp [row.rank,List.getD_eq_getElem?_getD,j.isLt]
  rw [Receipt.other,idx,if_congr (N.orientation ok j) rfl rfl,special_eq s j t.1 row.rank]
  let F := N.faces a
  let R := B.layout full F
  change Good (R.reserved j (a j)) (R.tested j (a j)) (R.S j (a j))
    (if B.pick j ∈ F then t.2 else point t.1 (a j))
  by_cases rot : B.pick j ∈ F
  · have on : a j = .on := by
      obtain ⟨k,hk,eq⟩ := mem_image.mp (mem_inter.mp rot).1
      exact B.reverse.injective eq ▸ (mem_filter.mp hk).2
    rw [on,ite_eq_left rot]
    change Good (if B.pick j ∈ F then B.rightLink full j else B.leftLink full j)
      ((Rotation.plan W F).U (B.pick j))
      ((if B.pick j ∈ F then B.swapAllow j else B.allow j) .on) t.2
    rw [ite_eq_left rot,ite_eq_left rot,(Rotation.rotated W rot).1]
    exact row.reverse
  rw [ite_eq_right rot]
  have left := (Orient.unchanged W rot).1
  have right := (Orient.unchanged W rot).2.1
  have same : R.S j = B.allow j := ite_eq_right rot
  rw [same]
  cases a j with
  | on =>
    change Good (if B.pick j ∈ F then B.rightLink full j else B.leftLink full j)
      ((Rotation.plan W F).U (B.pick j)) _ _
    rw [ite_eq_right rot,left]
    exact row.plain
  | offLeft =>
    change Good (W.plan.a (B.pick j)) ((Rotation.plan W F).U (B.pick j)) _ _
    rw [left]
    exact row.left
  | offRight =>
    change Good (W.plan.a (B.pick j)) ((Rotation.plan W F).W (B.pick j)) _ _
    rw [right]
    exact row.right

end Network
end Reservations.Assembly.Discount.Cutoff.Batch
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Network.card_spec
