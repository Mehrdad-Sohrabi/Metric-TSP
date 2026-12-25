import Reservations.SiteDenseSecond
import Reservations.SiteLowBonus
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Paying every remaining upper second-branch contact at positive pair mass

In the only exceptional one-component case the large assignments all
lie in C₀. The resulting unused charge a_z θ pays (γ+σ)θ and J₃.
Both pieces together also fit the debit in the seven-term spoke bound.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2700000
set_option maxRecDepth 6700
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x) {w : Fin L.m → ℝ}

theorem second_half_rate {i : Fin L.m} (hl : highLower L rx i = false) :
    (cQ:ℝ)*Sites.α 0.5 ≤ highA L i := by
  have hz := Grid.sc_le (le_of_not_ge (of_decide_eq_false hl : ¬ exactRate L rx i ≤ 0.5))
  rw [exactRate_cast,show ((0.5:ℚ):ℝ) = 0.5 by norm_num] at hz
  rw [highA,high_alpha_cast (by decide +kernel : (0.5:ℚ) ≤ 1),
    show ((0.5:ℚ):ℝ) = 0.5 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ small_price_facts.2.2.2.1
  rcases (rate_ceiling L i).eq_or_lt with he|he
  · rw [he,Incidence.alpha_above Incidence.paperPolicy.theta_lt
      (sub_le_self _ Incidence.paperPolicy.theta_nn) le_rfl]
    exact (Incidence.alpha_interval Incidence.paperPolicy.theta_nn
      Incidence.paperPolicy.theta_lt (by norm_num) (by norm_num : (0.5:ℝ) ≤ 1)).2
  exact alpha_below_mono (by norm_num) he hz

theorem second_half_cost {i : Fin L.m} (hl : highLower L rx i = false) :
    ((gamma:ℝ)+Sites.σ)*Column.theta + highJ3 L i ≤
      min (highA L i * Column.theta) (largeLimit L i) := by
  have hd := Grid.sc_le (by decide +kernel : (gamma+Sites.σ)*Column.theta +
      Column.d*Column.theta - 2*Sites.L*(1-51/100) ≤ cQ*Sites.α 0.5*Column.theta)
  have he := Grid.sc_le (by decide +kernel : (gamma+Sites.σ)*Column.theta +
      48/100*(1-51/100) ≤ cQ*Sites.α 0.5*Column.theta)
  have hσ := Grid.sc_le (by decide +kernel : (gamma+Sites.σ)*Column.theta ≤
      (gamma+3/100)*Column.theta)
  have hcost : (0:ℝ) ≤ Sites.L := by exact_mod_cast (by decide +kernel : 0 ≤ Sites.L)
  push_cast at hd he hσ
  have ha := mul_le_mul_of_nonneg_right (second_half_rate L rx hl)
    (show (0:ℝ) ≤ Column.theta from Incidence.paperPolicy.theta_nn)
  have hj : highJ3 L i ≤ 0.48*(1-(L.trial i).z) := min_le_left ..
  have hk : highJ3 L i ≤ (d:ℝ)*Column.theta - 2*(Sites.L:ℝ)*(1-(L.trial i).z) :=
    min_le_right ..
  refine le_min ?_ ?_
  · rcases le_total (L.trial i).z 0.51 with hz|hz
    · linarith only [ha,hk,hd,mul_le_mul_of_nonneg_left hz hcost]
    linarith only [ha,hj,he,hz]
  rw [largeLimit]
  linarith only [hj,hσ]

theorem strict_extra_zero (hw : WitnessDirections L w) {i : Fin L.m}
    (full : (L.localPlan (L.site i)).Full) (hi : highSingle L i)
    (hl : highLower L rx i = false) (hp : 0 < (L.trial i).x) :
    extraContact L rx i (w i) = 0 := by
  rw [extraContact]
  split
  next hc =>
    have hk := (strict_second_support L full hi hp hc).1
    have hu := strict_second_unused L rx full hi hp hc
    have hh := second_half_cost L rx hl
    have h0 := highSurplus_nn L rx i full
    have hg := mul_nonneg gamma_nn (witness_nn L hw i)
    have hn : ¬usesLarge L rx i := fun h => Bool.false_ne_true (hl.symm.trans h.2.1)
    have h2 : ¬ 2 ≤ (L.step i).increase (L.site i) := by have := hc.2.1; omega
    refine max_eq_left (sub_nonpos.mpr ?_)
    rw [spokeCharge,ite_eq_right h2,ite_eq_left hc.1]
    refine le_trans ?_ (hh.trans (min_le_min hu le_rfl))
    rw [contactGap,residualContact,ite_eq_right hk,ite_eq_right hn,highAssignedExtra,
      Sites.High.assignedExtra,upperExtra,highOutstanding,ite_eq_left hc.2.1,highAdditional]
    simp only [hc.1,hl,ite_true,Bool.false_eq_true,ite_false,Rat.cast_mul,Rat.cast_add,
      show Sites.γ = gamma from rfl,show Sites.θ = Column.theta from rfl]
    linarith only [h0,hg]
  rfl

theorem strict_upper_correction (hw : WitnessDirections L w) {i : Fin L.m}
    (full : (L.localPlan (L.site i)).Full) (hi : highSingle L i)
    (hl : highLower L rx i = false) (hp : 0 < (L.trial i).x) (l : ℝ) :
    countCorrection L rx i l (w i) =
      if 2 ≤ (L.step i).increase (L.site i) ∧ (L.trial i).z ≤ 0.61 then -highExteriorExtra L i
      else highImprovement L rx i - highUnused L rx i + spokeCharge L rx i - highExteriorExtra L i := by
  rw [countCorrection,highCorrection,strict_extra_zero L rx hw full hi hl hp]
  simp only [hl,Bool.false_eq_true,ite_false,add_zero]
  split <;> ring

end Reservations.Assembly
