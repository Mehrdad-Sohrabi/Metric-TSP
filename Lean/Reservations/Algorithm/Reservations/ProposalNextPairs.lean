import Reservations.ProposalNextCrowded
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The two-pole middle obstruction using the actual joint row mass -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset Column HeadPole
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 6900
variable {I V : Type*} (D : Cell I V) {G : SimpleGraph V} {v w : V} {r : ℝ}

theorem lesser_hit (hne : v ≠ w) (hv : v ∈ D.rem) (hw : w ∈ D.rem) :
    D.lesser v w ≤ D.hitMass (D.hitsBoth v w)/2 := by
  rw [lesser,hitMass,sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [hitsBoth]
  split
  · have ht : ({v,w} : Finset V) ⊆ D.rem := insert_subset hv (singleton_subset_iff.mpr hw)
    have h := (sum_le_sum_of_subset_of_nonneg (f := D.share i) ht
      (fun _ hj _ => D.nonneg i hi _ hj)).trans (D.row i hi)
    rw [sum_pair hne] at h
    linarith only [h,min_le_left (D.share i v) (D.share i w),min_le_right (D.share i v) (D.share i w)]
  next h =>
    rw [zero_div]
    exact le_of_not_gt fun hh => h (lt_min_iff.mp hh)

theorem pair_pressure (hne : v ≠ w) (hl : D.large = {v,w})
    (he : D.e < 0.4) (he' : (y:ℝ) < D.e) (hr : 0 ≤ r)
    (hp : allowance D.e + r < D.loss-D.debit+D.targetCost)
    (hu : D.lesser v w ≤ (1+D.e)/2) :
    D.e + (D.topDef v + D.topDef w) + r < 0.577 ∧
    D.targetCost ≤ 0.06179 ∧
    2*(allowance D.e + r + (D.topDef v + D.topDef w) - 0.06179) <
      D.hitMass (D.hitsBoth v w) := by
  have hv := D.large_sub (show v ∈ D.large by simp [hl])
  have hw := D.large_sub (show w ∈ D.large by simp [hl])
  have ht : ({v,w} : Finset V) ⊆ D.rem := hl ▸ D.large_sub
  have cost : allowance D.e + r + (D.topDef v + D.topDef w) < D.lesser v w + D.targetCost := by
    linarith only [hp,D.away_poles hne hv hw,D.two_debit hne hl]
  have cost' : D.e + (D.topDef v + D.topDef w) + r < 0.515 + D.targetCost := by
    rw [allowance] at cost
    linarith only [cost,hu,he]
  have hT : D.topDef v + D.topDef w < 0.30 := by
    by_contra! hh
    linarith only [cost',hr,D.target_large_deficit hne hl he' hh]
  have h₁ (a) : 1-D.b a ≤ D.topDef a := le_max_right _ _
  have h₂ (a) : 0 ≤ D.topDef a := le_max_left _ _
  have bv : 0.53 < D.b v := by linarith only [hT,h₁ v,h₂ w]
  have bw : 0.53 < D.b w := by linarith only [hT,h₁ w,h₂ v]
  have hs : D.rem \ {v,w} ⊆ D.rem := sdiff_subset
  have hd := D.away_cut ht
  rw [sum_pair hne] at hd
  have bound : (∑ a ∈ D.rem \ {v,w}, D.b a) ≤ D.e + (D.topDef v + D.topDef w) := by
    linarith only [hd,h₁ v,h₁ w]
  have eq : D.targetCost = ∑ a ∈ D.rem \ {v,w}, targetPrice (D.b a) := by
    rw [targetCost,← sum_sdiff ht,sum_pair hne,target_off bv,target_off bw,zero_add,add_zero]
  have t : D.targetCost ≤ 0.06179 := by
    have hsmall : (∑ a ∈ D.rem \ {v,w}, D.b a) ≤ 0.67 := by
      have h₃ := D.target_sum hs
      rw [← eq] at h₃
      linarith only [bound,h₃,cost',hr,he,hT]
    rw [eq]
    linarith only [D.target_tiny hs hsmall]
  exact ⟨by linarith only [cost',t], t,
    by linarith only [cost,t,D.lesser_hit hne hv hw]⟩

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.pair_pressure
