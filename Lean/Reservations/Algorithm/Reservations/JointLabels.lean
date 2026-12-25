import Reservations.JointContactFee
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Disjoint charges on interval contacts and reserved pair labels -/
noncomputable section
namespace Reservations.Assembly
open TSPGap Finset Classical RecursiveTSP Column Grid Laminar Bands.Schedules
set_option maxHeartbeats 1750000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
    (C : ChildTrees D) (L : D.Schedules hx) {K T : Finset (Label n)}
    (hc : IsMetric c) (ht : IsKruskal (-c) K)

include hc in
theorem pairs_unused (W : Realized L T) (p : Portions L K) :
    atSites L W.fixedLabel ≤ ∑ e ∈ univ.biUnion (pairLabels L), unusedFee p e := by
  rw [sum_biUnion (distinct_pairs L hc)]
  refine sum_le_sum fun i _ => (pair_premium W hc i).trans_eq ?_
  apply sum_congr rfl
  intro e he
  have hz : ∑ j, p.portions j e = 0 := sum_eq_zero fun j _ => p.free i e he j
  rw [unusedFee,hz,sub_zero]

theorem labels_paid (W : Realized L T) {E : Finset C.Edge} (hE : ∀ a ∈ E, CreditEdge C L a) :
    (∑ a ∈ E, contactFee C a) + atSites L W.fixedLabel ≤
      ∑ e, unusedFee ((C.fullPrescription K).links L hc ht).ledger e := by
  let f := unusedFee ((C.fullPrescription K).links L hc ht).ledger
  have dis : Disjoint (E.biUnion (contactSet C)) (univ.biUnion (pairLabels L)) := by
    refine disjoint_left.mpr ?_
    intro e hl hr
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hl
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    exact disjoint_left.mp (contacts_pair C L hc (hE a ha) i) h hi
  have first : ∑ a ∈ E, contactFee C a ≤ ∑ e ∈ E.biUnion (contactSet C), f e := by
    rw [sum_biUnion (contacts_distinct C hc E)]
    exact sum_le_sum fun a ha => contact_le C L hc ht (hE _ ha)
  have second : atSites L W.fixedLabel ≤ ∑ e ∈ univ.biUnion (pairLabels L), f e :=
    pairs_unused L hc W _
  have pay := add_le_add first second
  rw [← sum_union dis] at pay
  exact pay.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => unused_nonneg L hc _ _)

end Reservations.Assembly
