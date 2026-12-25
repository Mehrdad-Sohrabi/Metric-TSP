import Reservations.ProposalTodayMiddle
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Two poles with combined deficiency at least 0.30

The off-pole mass is at most q = e + T₀. Below q = 0.67 at most
one off-pole child can require a surcharge. Below q = 0.75 neither
pole can require one. These are the three ranges of the middle
estimate in §8.
-/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset Column HeadPole
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 6600
variable {I V : Type*} (D : Cell I V) {G : SimpleGraph V}

theorem target_tiny {S : Finset V} (hs : S ⊆ D.rem) (hh : ∑ v ∈ S, D.b v ≤ 0.67) :
    (∑ v ∈ S, targetPrice (D.b v)) ≤ 0.167*0.37 := by
  have zero {v : V} (hv : D.b v ≤ 0.335) : targetPrice (D.b v) = 0 := by
    rw [targetPrice,ite_eq_right (fun h => hv.not_gt h.1),
      ite_eq_right (fun h => by linarith only [hv,h.1])]
  by_cases h : ∃ v ∈ S, 0.335 < D.b v
  · obtain ⟨v,hv,hp⟩ := h
    rw [sum_eq_single_of_mem v hv]
    · exact target_cap _
    intro w hw hne
    apply zero
    have sub : ({v,w} : Finset V) ⊆ S := insert_subset hv (singleton_subset_iff.mpr hw)
    have b := (sum_le_sum_of_subset_of_nonneg (f:=D.b) sub
      (fun _ hi _ => D.b_nn (hs hi))).trans hh
    rw [sum_pair hne.symm] at b
    linarith only [b,hp]
  rw [sum_eq_zero (fun v hv => zero (le_of_not_gt (fun hp => h ⟨v,hv,hp⟩)))]
  norm_num

theorem target_large_deficit {v w : V} (hne : v ≠ w) (h : D.large = {v,w})
    (he : (y:ℝ) < D.e) (hT : 0.30 ≤ D.topDef v + D.topDef w) :
    D.targetCost ≤ D.e + (D.topDef v + D.topDef w) - 0.515 := by
  let q := D.e + (D.topDef v + D.topDef w)
  have hv : v ∈ D.large := by simp [h]
  have hw : w ∈ D.large := by simp [h]
  have sub : ({v,w} : Finset V) ⊆ D.rem := h ▸ D.large_sub
  let S := D.rem \ {v,w}
  have hs : S ⊆ D.rem := sdiff_subset
  have hb : (∑ u ∈ S, D.b u) ≤ q := by
    have hh := D.away_cut sub
    rw [sum_pair hne] at hh
    unfold q S topDef
    linarith only [hh,le_max_right (0:ℝ) (1-D.b v),le_max_right (0:ℝ) (1-D.b w)]
  have hq := (D.target_sum hs).trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 0.167))
  have hn : (0.282:ℝ) < D.e := (by norm_num [y] : (0.282:ℝ) < y).trans he
  rw [targetCost,← sum_sdiff sub,sum_pair hne]
  change (∑ u ∈ S, targetPrice (D.b u)) + _ ≤ q - 0.515
  rcases le_or_gt (0.75:ℝ) q with h₁|h₁
  · linarith only [hq,h₁,target_pole (mem_filter.mp hv).2,target_pole (mem_filter.mp hw).2]
  have h₂ : 0.53 < D.b v ∧ 0.53 < D.b w := by
    unfold q topDef at h₁
    constructor <;> linarith only [h₁,hn,le_max_left (0:ℝ) (1-D.b v),
      le_max_right (0:ℝ) (1-D.b v),le_max_left (0:ℝ) (1-D.b w),le_max_right (0:ℝ) (1-D.b w)]
  rw [target_off h₂.1,target_off h₂.2,add_zero,add_zero]
  rcases le_or_gt (0.67:ℝ) q with h₃|h₃
  · linarith only [hq,h₃]
  have hh := D.target_tiny hs (hb.trans h₃.le)
  unfold q
  linarith only [hh,hT,hn]

theorem middle_pair (hc : G.Preconnected) (hs : D.NoSplit G)
    {v w : V} (hne : v ≠ w) (h : D.large = {v,w})
    (he : (y:ℝ) < D.e) (hu : D.e < 0.4)
    (hT : 0.30 ≤ D.topDef v + D.topDef w) :
    D.loss-D.debit+D.targetCost ≤ allowance D.e := by
  have hv := D.large_sub (show v ∈ D.large by simp [h])
  have hw := D.large_sub (show w ∈ D.large by simp [h])
  rw [allowance]
  linarith only [D.away_poles hne hv hw,D.two_debit hne h,
    D.lesser_le_excess hc hs hne hv hw,D.target_large_deficit hne h he hT,hu]

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.middle_pair
