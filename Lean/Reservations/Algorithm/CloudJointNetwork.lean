import CloudJointKit
import Reservations.CloudAchievedBatch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A batch replay from records

The omission program constructs the retained initial forest for each
parity query. Every extra link for a secondary row enters the kit once.
The final decision vector and kept multiset are those priced by the
network comparison. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Network
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Paper.Cable

set_option maxHeartbeats 1700000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full} {h : ℝ}
  {pay : Fin L.m → ℝ} (N : B.Network full h) (hT : Bands.Greedy L.priorityKey T)
  {a : Fin B.sites.card → Action} {D : Sheet}


structure Slots (a : Fin B.sites.card → Action) (r : Fin B.sitesᶜ.card → OutputRow) : Prop where
  left : ∀ j, Side (W.row (B.active a) (B.ext full) (B.keep j)).U (r j).1.1
  first : ∀ j, Names (W.row (B.active a) (B.ext full) (B.keep j)).mate (r j).1.2.1
  second : ∀ j, Names (W.row (B.active a) (B.ext full) (B.keep j)).link (r j).1.2.2
  extra : ∀ j, Copies (W.leftover (B.active a) (B.ext full) (B.keep j)).val (r j).2

structure SheetAt (a : Fin B.sites.card → Action) (D : Sheet) : Prop where
  base : Copies W.baseTree.val D.1
  bands : ∀ b ∈ D.2.1, ∃ j, Presents L T (B.active a) (B.ext full) h
    (N.prior (B.active a)) j b
  cover : ∀ i ∈ B.active a, ∃ b ∈ D.2.1, Presents L T (B.active a) (B.ext full) h
    (N.prior (B.active a)) (L.site i).level b
  rows : ∃ r, Slots (B:=B) (full:=full) a r ∧
    D.2.2.1 = (descending B.sitesᶜ.card B.sitesᶜ.card).map r
  candidates : ∃ p, Prepared (fun i => W.plan.a (B.pick i)) ((N.play hT).data a).fixedOf
      (fun i => L.U (B.pick i)) (fun i => L.V (B.pick i)) p ∧
    D.2.2.2 = (List.finRange B.sites.card).map p

theorem extra_sum (a : Fin B.sites.card → Action) :
    (∑ j, (W.leftover (B.active a) (B.ext full) (B.keep j)).val) =
      ∑ i, (W.leftover (B.active a) (B.ext full) i).val := by
  have all : univ.image B.keep = B.sitesᶜ := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact B.sitesᶜ.orderEmbOfFin_mem rfl j
    intro hi
    obtain ⟨j,hj⟩ := (B.sitesᶜ.range_orderEmbOfFin rfl).ge hi
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  have eq : (∑ j, (W.leftover (B.active a) (B.ext full) (B.keep j)).val) =
      ∑ i ∈ univ.image B.keep, (W.leftover (B.active a) (B.ext full) i).val := by
    symm
    exact sum_image B.forward.injective.injOn
  rw [eq,all]
  refine sum_subset (subset_univ _) ?_
  intro i _ hi
  have chosen := not_not.mp (mt mem_compl.mpr hi)
  have principal := (direct_off L (B.inc i chosen).1.2.1).1
  simp only [Realized.leftover,ite_eq_left principal,empty_val]

theorem reconstructed (ok : N.SheetAt hT a D) :
    (N.play hT).Reconstruction a (unpack D) := by
  obtain ⟨r,rows,eq⟩ := ok.rows
  have rm : Records (N.exchange a) (collect D.2.1) :=
    collect_spec W hT N.hh (B.valid full N.apart a) (N.order _ (B.active_sub a))
      ok.bands ok.cover
  have rest := extra_rows r (fun j => (W.leftover (B.active a) (B.ext full) (B.keep j)).val)
    rows.extra
  rw [extra_sum (full:=full) a,←eq] at rest
  refine ⟨(remove_spec ok.base rm).append rest,?_,ok.candidates⟩
  refine ⟨fun j => (r j).1,⟨rows.left,rows.first,rows.second⟩,?_⟩
  simp only [unpack,eq,List.map_map,Function.comp_def]

variable {α : Type}
theorem evaluated (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (count : α → ℕ) (build : α × History → Sheet) (z : α)
    (size : count z = B.sites.card)
    (inputs : ∀ s : History, s.length ≤ B.sites.card →
      N.SheetAt hT (Paper.Cable.read B.sites.card s) (build (z,s)))
    (fee : ∀ J ⊆ B.sites, ∀ i ∈ B.sites, ∀ U : L.Anchor i (L.U i) (anchorMass L i),
      ∀ Y : L.Anchor i (L.V i) (anchorMass L i),
      pay i ≤ 2.68 * (L.adjustedUnit i * (h - (Orient.loss L (N.side J) i +
        L.contactPremium i (L.U i) U.A + L.contactPremium i (L.V i) Y.A)))) :
    let ans := runBatch count build z
    let v := Paper.Cable.read B.sites.card ans.1
    let kit := ((N.play hT).certified v)
    ans.1.length = B.sites.card ∧ Copies (copies univ kit.kept) ans.2 ∧
    kit.orders.decisions kit.kept ∧ TourAt c (N.replayPrice hT v) ∧
      N.replayPrice hT v ≤ priceCap W (∑ i ∈ B.sites, pay i) := by
  obtain ⟨len,decision,links⟩ := (N.play hT).result_correct count (unpack ∘ build) z size
    (fun s le => N.reconstructed hT (inputs s le))
  exact ⟨len,links,decision,N.replay_tour hc hT hn unit _ decision,N.replay_price hc hT _ fee⟩

end Reservations.Assembly.Discount.Cutoff.Batch.Network
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Network.evaluated
