import Reservations.PairTour
import Reservations.RegionMap
import Reservations.CollectGrid

/-!
# Counting the removed children in an ordered schedule

A cell cannot occur twice, even if the schedule contains many regions.
The removed weight is exactly the sum of the two endpoint excesses at
each purchase price. The truncated charge bounds the site credit.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Column
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
variable (P : Schedules d hx)

def removals : Grid.Removed n := univ.biUnion fun i => (P.step i).ends

theorem removal_parent (i : Fin P.m) {U : Piece n} (h : U ∈ (P.step i).ends) :
    U ∈ (P.site i).children :=
  (P.avail i).sub (Region.Step.ends_sub (P.avail i) h)

theorem no_repeat {i j : Fin P.m} {U : Piece n}
    (ha : U ∈ (P.step i).ends) (hb : U ∈ (P.step j).ends) : i = j := by
  have h := Grid.child_unique (P.removal_parent i ha) (P.removal_parent j hb)
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (disjoint_left.mp (P.step j).disjoint_ends hb
      (P.order lt h (Region.Step.ends_sub (P.avail i) ha))).elim
  · exact eq
  · exact (disjoint_left.mp (P.step i).disjoint_ends ha
      (P.order gt h.symm (Region.Step.ends_sub (P.avail j) hb))).elim

theorem sum_removed (hc : IsMetric c) (f : Piece n → ℝ) :
    (∑ U ∈ (Grid.members c) ∩ P.removals, Grid.arrival hc d.u U * f U) =
      ∑ i, P.price i * (f (P.U i) + f (P.V i)) := by
  have sub : P.removals ⊆ Grid.members c := by
    intro U h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (Grid.child_info hc _ (P.removal_parent i hi)).1
  have dis : (↑(univ : Finset (Fin P.m)) : Set (Fin P.m)).PairwiseDisjoint
      (fun i => (P.step i).ends) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ a b => ne (P.no_repeat a b)
  rw [inter_eq_right.mpr sub,removals,sum_biUnion dis]
  refine sum_congr rfl fun i _ => ?_
  change (∑ U ∈ ({P.U i, P.V i} : Finset (Piece n)), Grid.arrival hc d.u U * f U) = _
  have ne : P.U i ≠ P.V i := (P.avail i).adj.ne
  rw [sum_pair ne,(Grid.child_info hc _ (P.U_mem i)).2,
    (Grid.child_info hc _ (P.V_mem i)).2,mul_add]
  rfl

theorem site_excess (hc : IsMetric c) (i : Fin P.m) :
    Grid.excess x (P.U i) + Grid.excess x (P.V i) = P.excess i := by
  have hu := (Grid.member_info (Grid.child_info hc _ (P.U_mem i)).1).2
  have hv := (Grid.member_info (Grid.child_info hc _ (P.V_mem i)).1).2
  rw [Grid.excess,Grid.excess,ite_eq_right hu,ite_eq_right hv,excess]
  ring

theorem removal_total (hc : IsMetric c) :
    Grid.group hc x d.u P.removals 4 = ∑ i, P.price i * P.excess i := by
  calc
    _ = ∑ U ∈ (Grid.members c) ∩ P.removals, Grid.arrival hc d.u U * Grid.excess x U := by
      unfold Grid.group
      rw [← filter_mem_eq_inter,sum_filter]
      refine sum_congr rfl fun U _ => ?_
      by_cases hr : U ∈ P.removals
      · simp [Grid.category,hr]
      simp only [Grid.category,hr,ite_false]
      split_ifs <;> first | rfl | contradiction
    _ = _ := by
      rw [P.sum_removed hc]
      exact sum_congr rfl fun i _ => congrArg _ (P.site_excess hc i)

theorem cap_credit (hc : IsMetric c) :
    (∑ i, P.price i * min (P.excess i) (hp:ℝ)) ≤ Grid.removedCap hc x d.u P.removals := by
  rw [Grid.removedCap,P.sum_removed hc]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (d.positive (P.site i).level).le
  rw [← P.site_excess hc]
  exact PairBudget.removal_credit (Grid.excess_nn hx (Grid.child_info hc _ (P.U_mem i)).1)
    (Grid.excess_nn hx (Grid.child_info hc _ (P.V_mem i)).1)

end Reservations.Bands.Schedules
