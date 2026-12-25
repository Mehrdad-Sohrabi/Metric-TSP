import Reservations.WallMiddle
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8, two poles. The directions lost before the local split can use
the return on the incoming cell. Only the live directions are tested.
If the return is capped, bound the loss using both fixed poles instead. -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset Column HeadPole
open scoped Classical
set_option maxHeartbeats 1000000
variable {I V : Type*} (D : Cell I V) {v w : V} {b live : ℝ}

private theorem small_target (hne : v ≠ w) (h : D.large = {v,w})
    (small : D.topDef v + D.topDef w < 0.30) :
    D.targetCost = ∑ a ∈ D.rem \ {v,w}, targetPrice (D.b a) := by
  unfold topDef at small
  have bv : 0.53 < D.b v := by
    linarith only [small,le_max_right (0:ℝ) (1-D.b v),le_max_left (0:ℝ) (1-D.b w)]
  have bw : 0.53 < D.b w := by
    linarith only [small,le_max_right (0:ℝ) (1-D.b w),le_max_left (0:ℝ) (1-D.b v)]
  have sub : ({v,w} : Finset V) ⊆ D.rem := h ▸ D.large_sub
  rw [targetCost,← sum_sdiff sub,sum_pair hne,target_off bv,target_off bw,zero_add,add_zero]

theorem middle_live (hne : v ≠ w) (h : D.large = {v,w})
    (lo : (y:ℝ) < D.e) (hi : D.e < 0.4) (nb : 0 ≤ b)
    (pressure : allowance D.e + b < D.loss-D.debit+D.targetCost)
    (split : 2 * D.lesser v w ≤ live + b) (cap : live ≤ 1 + D.e) :
    D.e + (D.topDef v + D.topDef w) + b/2 < 0.577 ∧ D.targetCost ≤ 0.06179 ∧
      2*(allowance D.e + (D.topDef v + D.topDef w) - 0.06179) + b < live ∧ D.e < live := by
  have hv := D.large_sub (show v ∈ D.large by simp [h])
  have hw := D.large_sub (show w ∈ D.large by simp [h])
  have cost : allowance D.e + b + (D.topDef v + D.topDef w) < D.lesser v w + D.targetCost := by
    linarith only [pressure,D.away_poles hne hv hw,D.two_debit hne h]
  have price : D.e + (D.topDef v + D.topDef w) + b/2 < 0.515 + D.targetCost := by
    rw [allowance] at cost
    linarith only [cost,hi,split,cap]
  have small : D.topDef v + D.topDef w < 0.30 := by
    by_contra! le
    linarith only [price,nb,D.target_large_deficit hne h lo le]
  have sub : ({v,w} : Finset V) ⊆ D.rem := h ▸ D.large_sub
  have away := D.away_cut sub
  rw [sum_pair hne] at away
  have eq := D.small_target hne h small
  have t : D.targetCost ≤ 0.06179 := by
    have hs : D.rem \ {v,w} ⊆ D.rem := sdiff_subset
    have nt := D.target_sum hs
    rw [←eq] at nt
    rw [eq]
    apply (D.target_tiny hs ?_).trans (by norm_num)
    unfold topDef at price
    linarith only [price,nb,away,nt,le_max_right (0:ℝ) (1-D.b v),le_max_right (0:ℝ) (1-D.b w)]
  refine ⟨by linarith only [price,t],t,by linarith only [cost,t,split],?_⟩
  have he := (by norm_num [y] : (0.282:ℝ) < y).trans lo
  rw [allowance,topDef,topDef] at cost
  linarith only [cost,t,split,nb,he,le_max_left (0:ℝ) (1-D.b v),le_max_left (0:ℝ) (1-D.b w)]

theorem middle_capped (hne : v ≠ w) (h : D.large = {v,w})
    (lo : (y:ℝ) < D.e) (hi : D.e < 0.4)
    (pressure : allowance D.e + 0.7115 < D.loss-D.debit+D.targetCost) :
    D.e < 0.299 ∧ 1.11 < D.b v ∧ 1.11 < D.b w ∧ D.targetCost = 0 := by
  have hv := D.large_sub (show v ∈ D.large by simp [h])
  have hw := D.large_sub (show w ∈ D.large by simp [h])
  have lv := (sum_le_sum (s:=D.live) fun i _ => min_le_left (D.share i v) (D.share i w)).trans (D.col v hv)
  have lw := (sum_le_sum (s:=D.live) fun i _ => min_le_right (D.share i v) (D.share i w)).trans (D.col w hw)
  change D.lesser v w ≤ D.b v at lv
  change D.lesser v w ≤ D.b w at lw
  have sub : ({v,w} : Finset V) ⊆ D.rem := h ▸ D.large_sub
  have away := D.away_cut sub
  rw [sum_pair hne] at away
  have hs : D.rem \ {v,w} ⊆ D.rem := sdiff_subset
  have nn : 0 ≤ ∑ a ∈ D.rem \ {v,w}, D.b a := sum_nonneg (fun _ ha => D.b_nn (hs ha))
  rw [allowance] at pressure
  have cost := D.away_poles hne hv hw
  have debit := D.two_debit hne h
  have small : D.topDef v + D.topDef w < 0.30 := by
    by_contra! le
    linarith only [cost,debit,pressure,D.target_large_deficit hne h lo le,lv,lw,away,nn,hi]
  have eq := D.small_target hne h small
  have t := D.target_sum hs
  rw [←eq] at t
  have he := (by norm_num [y] : (0.282:ℝ) < y).trans lo
  have nd : 0 ≤ D.topDef v + D.topDef w := add_nonneg (le_max_left _ _) (le_max_left _ _)
  have tiny : (∑ a ∈ D.rem \ {v,w}, D.b a) ≤ 0.335 := by
    linarith only [cost,debit,pressure,nd,lv,lw,away,t,he]
  have zero : D.targetCost = 0 := by
    rw [eq]
    refine sum_eq_zero fun a ha => ?_
    have small := (single_le_sum (f:=D.b) (fun i hi => D.b_nn (hs hi)) ha).trans tiny
    rw [targetPrice,ite_eq_right (fun h => small.not_gt h.1),
      ite_eq_right (fun h => by linarith only [small,h.1])]
  refine ⟨?_,?_,?_,zero⟩ <;>
    linarith only [cost,debit,pressure,nd,lv,lw,away,zero,he,nn]

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.middle_live
#print axioms Reservations.Laminar.HeadTripod.Cell.middle_capped
