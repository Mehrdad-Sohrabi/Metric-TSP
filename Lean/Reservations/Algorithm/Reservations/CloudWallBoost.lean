import Reservations.CloudWallRelief
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The live lesser-share argument can use a smaller trigger if the
proposal is to recover the entire effective selective charge. -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset SimpleGraph
open scoped Classical
variable {I V : Type*} (D : Cell I V) {G : SimpleGraph V}

def extended (j : V → ℝ) (v w : V) (b : ℝ) : Prop :=
  D.target j v w < 1/2 ∧ D.target j v w + 3/2 * D.e - (relief D.e+b) < D.lesser v w

theorem extended_of_gap (hc : G.Preconnected) (h : D.NoSplit G)
    (he : 0 ≤ D.e) {v w : V} (hvw : v ≠ w) (hl : D.large = {v,w})
    (j : V → ℝ) (hj : ∀ u ∈ D.rem, 0 ≤ j u)
    {b : ℝ} (hb : b ≤ extraRelief D.e)
    (hg : D.extraDebit j + 3/2 * D.e - (relief D.e+b) < D.loss) : D.extended j v w b := by
  have hv : v ∈ D.rem := D.large_sub (show v ∈ D.large by simp [hl])
  have hw : w ∈ D.rem := D.large_sub (show w ∈ D.large by simp [hl])
  have L := D.away_poles hvw hv hw
  have B := D.lesser_le_excess hc h hvw hv hw
  have R : relief D.e+b ≤ D.e/4 := (add_le_add le_rfl hb).trans (broad_relief_le he)
  rw [D.two_extra hvw hl j hj] at hg
  have hv0 : 0 ≤ D.topDef v + j v := add_nonneg (le_max_left _ _) (hj v hv)
  have hw0 : 0 ≤ D.topDef w + j w := add_nonneg (le_max_left _ _) (hj w hw)
  unfold extended target
  rcases le_total (1/2) (D.topDef v + j v) with hv'|hv'
  · rw [min_eq_left hv'] at hg
    have h0 : 0 ≤ min (1/2) (D.topDef w + j w) := le_min (by norm_num) hw0
    exfalso
    linarith
  rw [min_eq_right hv'] at hg
  rcases le_total (1/2) (D.topDef w + j w) with hw'|hw'
  · rw [min_eq_left hw'] at hg
    exfalso
    linarith
  rw [min_eq_right hw'] at hg
  constructor <;> linarith


theorem extended_rate (hc : G.Preconnected) (hs : D.NoSplit G)
    {v w : V} (vw : v ≠ w) (h : D.large = {v,w})
    (j : V → ℝ) (hj : ∀ i ∈ D.rem, 0 ≤ j i)
    (lo : 0.28299968382075 < D.e) (hi : D.e < 0.4)
    {b : ℝ} (hb : b ≤ extraRelief D.e)
    (gap : D.extraDebit j + 3/2 * D.e - (relief D.e+b) < D.loss) :
    D.extended j v w b ∧ 0 ≤ D.target j v w ∧
      D.target j v w ≤ (1+D.e)/2 - D.lesser v w + D.target j v w ∧
      (1+D.e)/2 - D.lesser v w + D.target j v w < 0.287 ∧
      (b = 0 → (1+D.e)/2 - D.lesser v w + D.target j v w < 0.227) := by
  have hv := D.large_sub (show v ∈ D.large by simp [h])
  have hw := D.large_sub (show w ∈ D.large by simp [h])
  have cap := D.lesser_le_excess hc hs vw hv hw
  have eligible := D.extended_of_gap hc hs (by linarith only [lo]) vw h j hj hb gap
  have av : 0 ≤ D.topDef v + j v := add_nonneg (le_max_left _ _) (hj _ hv)
  have aw : 0 ≤ D.topDef w + j w := add_nonneg (le_max_left _ _) (hj _ hw)
  have fee := eligible.2
  rw [relief,ite_eq_left ⟨lo,hi⟩] at fee
  have wide : b ≤ 0.06035 := hb.trans (by unfold extraRelief;split <;> norm_num)
  refine ⟨eligible,?_,by linarith only [cap],by linarith only [fee,wide,lo],?_⟩
  · unfold target
    linarith only [av,aw]
  intro zero
  linarith only [fee,zero,lo]

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.extended_rate
