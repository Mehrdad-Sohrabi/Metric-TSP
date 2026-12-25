import Reservations.MixedHeadPayment
import Reservations.CloudWallGap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Disjointness leaves room for only one mixed surcharge outside the two poles. -/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open HeadPole (unused headCoeff)
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 5400

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (P : d.Region)
  {U V : Piece (n+1)} {z : ℝ}

private theorem mixed_unused (b : ℝ) : ω .mixed b ≤ unused b := by
  have ht : τ b ≤ unused b := calc
    _ ≤ (1-b)*bStar := min_le_right _ _
    _ ≤ unused b * bStar := mul_le_mul_of_nonneg_right (le_max_right _ _) (by norm_num [bStar])
    _ ≤ _ := mul_le_of_le_one_right (le_max_left _ _) (by norm_num [bStar])
  have hm : min b (1-b) ≤ unused b := (min_le_right _ _).trans (le_max_right _ _)
  rw [ω,ite_eq_left rfl]
  exact (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num [splitWeight]))
    (mul_le_mul_of_nonneg_left hm (by norm_num [splitWeight]))).trans_eq (by ring)

private theorem target_support {b : ℝ} (h : surcharge b ≠ 0) : 0.335 < b ∧ b ≤ 0.53 := by
  rw [surcharge_cases] at h
  split_ifs at h with hi hi
  · exact ⟨hi.1,by linarith only [hi.2]⟩
  · exact ⟨by linarith only [hi.1],hi.2⟩
  exact (h rfl).elim

private theorem target_cap (b : ℝ) : surcharge b ≤ 0.012543 := by
  rw [surcharge_cases]
  split_ifs <;> linarith only [min_le_right b (0.37:ℝ)]

theorem two_pole_sizes
    (hz : unused (P.outer U) + unused (P.outer V) ≤ z) (hu : z ≤ 0.266) :
    0.70 ≤ P.outer U ∧ 0.70 ≤ P.outer V := by
  unfold unused at hz
  constructor <;> linarith only [hz,hu,
    le_max_right (0:ℝ) (1-P.outer U),le_max_right (0:ℝ) (1-P.outer V),
    le_max_left (0:ℝ) (1-P.outer U),le_max_left (0:ℝ) (1-P.outer V)]

theorem off_mass (h : eligibleRegion P)
    (hu : U ∈ P.children) (hv : V ∈ P.children) (ne : U ≠ V)
    (hz : unused (P.outer U) + unused (P.outer V) ≤ z) :
    (∑ i ∈ P.children \ {U,V}, P.outer i) ≤ Grid.excess x P.P + z := by
  have proper : P.P ≠ univ := fun he => h.1 (he.symm ▸ mem_univ _)
  have sub : ({U,V} : Finset _) ⊆ P.children := insert_subset hu (singleton_subset_iff.mpr hv)
  have eq := sum_sdiff (f:=P.outer) sub
  rw [P.all_outer,sum_pair ne] at eq
  rw [Grid.excess,ite_eq_right proper]
  unfold unused at hz
  linarith only [hz,eq,le_max_right (0:ℝ) (1-P.outer U),le_max_right (0:ℝ) (1-P.outer V)]

theorem two_pole_demand (h : eligibleRegion P)
    (hu : U ∈ P.children) (hv : V ∈ P.children) (ne : U ≠ V)
    (hz : unused (P.outer U) + unused (P.outer V) ≤ z) :
    Stage.demandAt L.regionList .combined (Bands.rootFree P.P) ≤ Grid.excess x P.P + 2*z := by
  let f := fun i => if i ∈ ({U,V} : Finset _) then unused (P.outer i) else P.outer i
  have sub : ({U,V} : Finset _) ⊆ P.children := insert_subset hu (singleton_subset_iff.mpr hv)
  have off : ∑ i ∈ P.children \ {U,V}, f i ≤ Grid.excess x P.P + z := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (off_mass P h hu hv ne hz)
    intro i hi
    exact ite_eq_right (mem_sdiff.mp hi).2
  rw [Stage.demandAt,L.scheduled_sum P h]
  calc
    _ ≤ ∑ i ∈ (L.localPlan P).candidates, f i := by
      refine sum_le_sum fun i _ => ?_
      unfold f
      split
      · exact mixed_unused _
      exact Stage.price_le .combined _
    _ ≤ ∑ i ∈ P.children, f i := by
      refine sum_le_sum_of_subset_of_nonneg (fun _ hi => L.candidate_child P hi) ?_
      intro i _ _
      unfold f
      split
      · exact le_max_left _ _
      exact P.outer_nn hx _
    _ = _ := (sum_sdiff (f:=f) sub).symm
    _ ≤ _ := by
      rw [sum_pair ne,show f U = unused (P.outer U) by simp [f],
        show f V = unused (P.outer V) by simp [f]]
      linarith only [off,hz]

theorem two_pole_targets (h : eligibleRegion P) (he : Grid.excess x P.P ≤ 0.4)
    (hu : U ∈ P.children) (hv : V ∈ P.children) (ne : U ≠ V)
    (hz : unused (P.outer U) + unused (P.outer V) ≤ z) (hi : z ≤ 0.266) :
    L.mixedTargets P ≤ 0.012543 ∧ (L.mixedTargets P = 0 ∨ 0.335 < Grid.excess x P.P + z) := by
  by_cases nil : L.mixedTargets P = 0
  · exact ⟨nil.trans_le (by norm_num),.inl nil⟩
  let S := P.children \ {U,V}
  have off : ∑ i ∈ S, P.outer i ≤ Grid.excess x P.P + z := off_mass P h hu hv ne hz
  obtain ⟨pu,pv⟩ := two_pole_sizes P hz hi
  have inside (i) (hi : i ∈ (L.localPlan P).candidates) (b : surcharge (P.outer i) ≠ 0) :
      i ∈ S := by
    refine mem_sdiff.mpr ⟨L.candidate_child P hi,?_⟩
    have cap := (target_support b).2
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> linarith
  unfold Bands.Schedules.mixedTargets at nil ⊢
  obtain ⟨i,mi,ni⟩ := exists_ne_zero_of_sum_ne_zero nil
  have mem := inside i mi ni
  have bi := (target_support ni).1
  have cost := (single_le_sum (f:=P.outer) (fun j _ => P.outer_nn hx j) mem).trans off
  refine ⟨?_,.inr (bi.trans_le cost)⟩
  rw [sum_eq_single_of_mem i mi]
  · exact target_cap _
  intro j mj ne'
  by_contra nj
  have mj' := inside j mj nj
  have sub : ({j,i} : Finset _) ⊆ S := insert_subset mj' (singleton_subset_iff.mpr mem)
  have both := (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => P.outer_nn hx k)).trans off
  rw [sum_pair ne'] at both
  linarith only [bi,(target_support nj).1,both,he,hi]

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.two_pole_targets
#print axioms Reservations.Laminar.HeadT1.two_pole_demand
