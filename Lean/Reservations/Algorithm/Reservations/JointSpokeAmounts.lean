import Reservations.JointSpokeBase
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The increment allowance at an upper-rate site, in original units -/
noncomputable section
namespace Reservations.Assembly.Discount
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules
open Bands.Region.Schedule (thresholdQ)
set_option maxHeartbeats 4400000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx) (rx : RationalData x)

def available (i : Fin L.m) :=
  Incidence.alpha thresholdQ (L.trial i).z * (1+(L.trial i).z+L.excess i-0.283)

def debit (i : Fin L.m) :=
  if highSecond L i then ((gamma:ℝ)+0.03)*theta + 0.48*(1-(L.trial i).z) else 0

theorem high_rat (i : Fin L.m) (hz : 0.61 ≤ (L.trial i).z) : 0.61 ≤ exactRate L rx i := by
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [exactRate_cast,show ((0.61:ℚ):ℝ) = 0.61 by norm_num]
  exact hz

theorem line_estimate (i : Fin L.m) (hz : 0.61 ≤ (L.trial i).z) :
    highImprovement L rx i ≤ (Sites.lam:ℝ)*(available L i-1.101) -
      2.70*((L.trial i).z+0.07220) := by
  have h := high_rat L rx i hz
  have hu : exactRate L rx i ≤ 1 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactRate_cast,Rat.cast_one]
    exact rate_ceiling L i
  have lo : highLower L rx i = false := decide_eq_false (by linarith)
  have he := Grid.sc_le (Sites.upper_discount
    (E:=exactSmall L rx i + exactLarge L rx i) h)
  unfold Sites.spokeLine at he
  rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_sub,Rat.cast_mul,high_alpha_cast hu,
    Rat.cast_sub,Rat.cast_add,exactTotal_cast,Rat.cast_add,Rat.cast_one,exactRate_cast,
    Rat.cast_mul,Rat.cast_add,exactRate_cast] at he
  rw [highImprovement,lo,available]
  norm_num [Sites.lambdaS] at he ⊢
  exact he

include rx in
theorem alpha_low (i : Fin L.m) (hz : 0.61 ≤ (L.trial i).z) :
    0.89 ≤ Incidence.alpha thresholdQ (L.trial i).z := by
  have hu : exactRate L rx i ≤ 1 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactRate_cast,Rat.cast_one]
    exact rate_ceiling L i
  have r := Grid.sc_le (Sites.line_rate (high_rat L rx i hz)).1
  rw [high_alpha_cast hu,exactRate_cast] at r
  norm_num at r ⊢
  exact r

theorem spare (i : Fin L.m) (h : highSingle L i) (hz : 0.61 ≤ (L.trial i).z) :
    (cQ:ℝ)*(available L i - highLargeInc L i) ≤ highUnused L rx i - debit L i := by
  have ha := alpha_low L rx i hz
  have hQ : (0:ℝ) ≤ cQ := by norm_num [Column.cQ]
  have hA : 0.89*(cQ:ℝ) ≤ highA L i := by
    rw [highA,mul_comm (cQ:ℝ)]
    exact mul_le_mul_of_nonneg_right ha hQ
  have hs : smallEx L i ≤ 0.283 := by
    have hh := (high_pair L i h).small
    rw [(smallerEnd_spec L i).2] at hh
    exact hh.trans (show (y:ℝ) ≤ 0.283 by norm_num [Column.y])
  have hc := (mul_le_mul_of_nonneg_right (highA_min L i h) (high_small_nn L i)).trans
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ highA L i by linarith only [hA,hQ]))
  have hθ : (0:ℝ) ≤ theta := by norm_num [Column.theta]
  have hb : ((gamma:ℝ)+0.03)*theta+0.48*(1-(L.trial i).z) ≤ highA L i * (theta:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hA hθ)
    norm_num [Column.gamma,Column.J,Column.p,Column.mu,Column.rho,Column.t,Column.theta,Column.cQ]
    linarith only [hz]
  have hm : (highM L rx i:ℝ) = 1+(L.trial i).z + if highSecond L i then (theta:ℝ) else 0 := by
    rw [highM,Rat.cast_add,Rat.cast_add,Rat.cast_one,exactRate_cast,
      apply_ite (fun z : ℚ => (z:ℝ)),Rat.cast_zero]
    rfl
  rw [highUnused,hm,available,debit]
  unfold highA at hb hc ⊢
  split <;> linarith only [hb,hc]

theorem credit_at (i : Fin L.m) (h : highSingle L i) (hz : 0.61 ≤ (L.trial i).z)
    (pos : 0 < highImprovement L rx i) :
    highImprovement L rx i ≤ face (L.trial i).z (highLargeInc L i) +
      (highUnused L rx i - min (highUnused L rx i) (debit L i)) :=
  basic_price hz pos (line_estimate L rx i hz)
    (sub_nonneg.mpr (min_le_left _ _))
    ((spare L rx i h hz).trans (sub_le_sub_left (min_le_right _ _) _))

#print axioms credit_at
end Reservations.Assembly.Discount
