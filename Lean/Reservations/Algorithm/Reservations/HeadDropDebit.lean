import Reservations.HeadDropMatrix
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Accounting for d′ on the actual remaining children
At a candidate the exterior comparison is charged only its part of d.
All other terms of d′ are covered by the supplemental head allowance
or the reserve of an original articulation. Savings are left intact.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod
open Bands.Region.Schedule
open scoped Classical
set_option maxHeartbeats 3500000

def candidateUnit (b : ℝ) := min b (max 0 (1-b))

theorem unit_bound {e r b : ℝ} (art cand : Prop) (he : 0 ≤ e) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hc : ¬art → r ≤ (Column.y:ℝ) → b < 1 → cand) :
    Child.distribution e * min b (min (1/2) (max 0 (1-b) + extra e r b)) ≤
    ((if art then min b (1/2) else 0) + supplement e r b art * Child.distribution e) +
      Child.distribution e * (if cand then candidateUnit b else 0) := by
  have hf := F_nn he
  have hj := extra_nn hr e b
  have hn : 0 ≤ (if cand then candidateUnit b else 0) := by
    split
    · exact le_min hb (le_max_left _ _)
    exact le_rfl
  have ht : min b (min (1/2) (max 0 (1-b) + extra e r b)) ≤ min b (1/2) :=
    min_le_min le_rfl (min_le_left _ _)
  by_cases ha : art
  · rw [ite_eq_left ha,supplement,ite_eq_left ha,zero_mul,add_zero]
    exact ((mul_le_mul_of_nonneg_left ht hf).trans
      (mul_le_of_le_one_left (le_min hb (by norm_num)) (F_le e))).trans
      (le_add_of_nonneg_right (mul_nonneg hf hn))
  rw [ite_eq_right ha,supplement,ite_eq_right ha,zero_add,mul_comm _ (Child.distribution e),
    ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hf
  by_cases hy : r ≤ (Column.y:ℝ)
  · rw [ite_eq_left hy]
    by_cases hbig : 1/2 < b
    · rw [ite_eq_left hbig]
      refine (min_le_of_right_le (min_le_right _ _)).trans ?_
      by_cases h1 : b < 1
      · rw [ite_eq_left (hc ha hy h1),candidateUnit,
          min_eq_right (max_le hb (by linarith only [hbig])),add_comm]
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h1)),zero_add]
      exact le_add_of_nonneg_right hn
    rw [ite_eq_right hbig,zero_add,ite_eq_left (hc ha hy (by linarith only [hbig])),
      candidateUnit,min_eq_left (le_max_of_le_right (by linarith only [hbig]))]
    exact min_le_left _ _
  rw [ite_eq_right hy]
  exact ht.trans (le_add_of_nonneg_right hn)

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (root : Fin (n+1)) (P : d.Region)

local notation "𝕄" => lossCell hn C L hc hK (T := T) root P
local notation "F" => Child.distribution (Grid.excess x P.P)

def candidateD := ∑ U ∈ (L.localPlan P).candidates, candidateUnit (P.outer U)
def savings := ∑ U ∈ (L.localPlan P).final, saved (Grid.excess x U) (P.outer U)

def extraUnit (U : Finset (Fin (n+1))) :=
  min (P.outer U) (min (1/2) (max 0 (1-P.outer U) +
    extra (Grid.excess x P.P) (Grid.excess x U) (P.outer U)))

theorem extraUnit_sum :
    (𝕄).extraDebit (poleFee P) = ∑ U ∈ (L.localPlan P).final, extraUnit P U :=
  rem_sum L P (extraUnit P)

def localExtra (V : Finset (Fin (n+1))) :=
  HeadPole.chainJoint P V - HeadPole.contCoeff*
    (P.outer V * Child.distribution (min (Grid.excess x P.P) (Grid.excess x V)))

theorem extraUnit_le {U : Finset (Fin (n+1))} (hu : U ∈ (L.localPlan P).final) :
    headCoeff * (F * extraUnit P U) + saved (Grid.excess x U) (P.outer U) ≤
      localExtra P U + headCoeff * (F *
        (if U ∈ (L.localPlan P).candidates then candidateUnit (P.outer U) else 0)) := by
  have h := (L.localPlan P).final_sub hu
  have hr : 0 ≤ Grid.excess x U := by rw [child_excess_eq P h]; exact P.child_excess hx h
  have eq : ¬articulation P U → Grid.excess x U ≤ (Column.y:ℝ) → P.outer U < 1 →
      U ∈ (L.localPlan P).candidates := by
    intro ha hy hb
    rw [child_excess_eq P h] at hy
    exact mem_filter.mpr ⟨hu,not_not.mp ha,hy,hb⟩
  have hw := mul_le_mul_of_nonneg_left
    (unit_bound _ _ (parent_excess_nn P hx) hr (P.outer_nn hx U) eq) head_nn
  unfold localExtra
  unfold extraUnit chainJoint
  dsimp only
  by_cases hcan : U ∈ (L.localPlan P).candidates <;>
    simp only [hcan,↓reduceIte] at hw ⊢ <;> linear_combination hw

theorem extraDebit_paid :
    headCoeff * (F * (𝕄).extraDebit (poleFee P)) + savings L P ≤
      (∑ U ∈ (L.localPlan P).final, localExtra P U) +
        headCoeff * (F * candidateD L P) := by
  have h := sum_le_sum (s := (L.localPlan P).final) fun U hu => extraUnit_le L P hu
  have hs : (L.localPlan P).candidates ⊆ (L.localPlan P).final := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hs] at h
  rw [extraUnit_sum]
  exact h

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.extraDebit_paid
