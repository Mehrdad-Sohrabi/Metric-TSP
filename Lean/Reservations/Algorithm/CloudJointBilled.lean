import CloudJointRedeem
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # All reservation tests, in occurrence order -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Network
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Paper.Cable Paper.Cable.Receipt Paper.Cable.ChoicesAt
set_option maxHeartbeats 1400000
set_option maxRecDepth 10200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full} {h : ℝ}
  {s : History} {D : Dispatch} {book : Stock}
  (N : B.Network full h) (hT : Bands.Greedy L.priorityKey T)
local notation "act" => Paper.Cable.read B.sites.card s
local notation "kit" => Flexible.certified (N.play hT) act
local notation "es" => Paper.Cable.replay (Prod.fst (prepare (unpack (fill D s)) s))

theorem lookup_kept (raw : N.InputAt act D) (i : Fin B.sitesᶜ.card) :
    Names ((kit).kept i) ((es).getD i.val (0,0)) := by
  have spec := N.reconstructed hT (N.fill_spec hT raw)
  obtain ⟨p,rows,list⟩ := spec.ordinary
  exact replay_lookup (D:=(prepare (unpack (fill D s)) s).1)
    ((N.play hT).init_correct spec) rows list i

theorem billed (raw : N.InputAt act D) (stock : B.StockAt full book) :
    let K := kit
    let r := causalReserved K.tests.core K.plan.a K.plan.b K.plan.U
    Instructions univ (Sum.elim K.tests.edge (fun j =>
      cheaper c (r j) (K.plan.alt j))) (Sum.elim K.tests.U K.plan.U)
      K.tests.restoreSet (issue (book,D,s,es)) := by
  obtain ⟨cards,cardOrder,card⟩ := stock.cards
  obtain ⟨tags,tagOrder,tag⟩ := stock.tickets
  dsimp only
  unfold issue
  simp only [cardOrder,tagOrder,List.map_map]
  refine sum_list _ _ ?_ ?_
  · intro j
    obtain ⟨p,spec,list⟩ := raw.anchors
    rw [list]
    exact N.card_spec hT spec (card j)
  intro j
  obtain ⟨r,spec,list⟩ := raw.commands
  have hit : D.2.2.1.reverse.getD (tags j).1 fallback = r j := by
    rw [list,(tag j).rank]
    exact command_at r j
  have kept : Names ((kit).kept j) ((es).getD (tags j).1 (0,0)) := by
    rw [(tag j).rank]
    exact N.lookup_kept hT raw j
  have cmd := command_spec (spec j)
  have sale := sold_spec (spec j) (tag j)
  exact ordinary_spec stock.rates hit cmd.1 cmd.2.1 cmd.2.2.1 sale.1 sale.2 kept
end Reservations.Assembly.Discount.Cutoff.Batch.Network
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Network.billed
