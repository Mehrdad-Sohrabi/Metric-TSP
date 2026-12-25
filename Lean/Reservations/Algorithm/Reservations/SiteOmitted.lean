import Reservations.SiteHighSettlement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Omitted attachment costs for the high comparison (S7)

At two or more nonprincipal components we keep the full omitted cost
as well as R−δ for every component beyond the second. The inequalities
below also leave γy/2 for restoration at the small member.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

theorem multi_budget (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hn : s.increase R ≠ 0) :
    (Sites.W₀:ℝ) + ((s.increase R:ℝ)-1)*(paperRates.R-0.073) +
      0.073*(s.increase R:ℝ) ≤ q.incidencePay hx s := by
  obtain ⟨hR,hd,hω,_⟩ := paper_secondary_rates
  rcases (q.sideCredit_bounds hx hs).2.eq_or_lt with hh|hh
  · have hb := q.strong_budget hx hs hh
    have ht : (s.trial x).b ≤ paperRates.θ := (q.selected _ hs).eligible.2.1
    have hθ := mul_nonneg (show 0 ≤ 2*paperRates.d+paperRates.ω by linarith only [hR,hd,hω])
      (sub_nonneg.mpr ht)
    have hk := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
    have ha := mul_nonneg (show 0 ≤ paperRates.d by linarith only [hR,hd])
      (sub_nonneg.mpr (q.bounded hx hs).2)
    have hw := Grid.sc_le (by decide +kernel : Sites.W₀ + 73/1000 ≤ Sites.Bplus)
    push_cast at hw
    linarith only [hb,hθ,hk,ha,hw]
  have hc := q.weak_budget hx hs hh hn (le_refl 0)
    (show paperRates.R+0 ≤ paperRates.d by simpa only [add_zero] using hd)
  have hr : 0 ≤ paperRates.R := by linarith only [hR]
  linarith only [hc,mul_nonneg hr (q.mateDifference_nn hs)]

end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem first_omission_rate : (0.640:ℝ)+(gamma:ℝ)*y/2+Sites.omittedCost ≤
    (Sites.W₀:ℝ)+(Column.R:ℝ)-0.073 := by
  have hh := Grid.sc_le (by decide +kernel :
    640/1000+gamma*y/2+Sites.omittedCost ≤ Sites.W₀+Column.R-73/1000)
  push_cast at hh
  linarith only [hh]

theorem second_omission_rate :
    max (2*(Sites.L:ℝ)*(1-0.61)) (((gamma:ℝ)+Sites.σ)*Column.theta+(gamma:ℝ)*y/2) +
      0.48*(1-0.61) + (gamma:ℝ)*y/2 + Sites.omittedCost ≤ (Column.R:ℝ)-0.073 := by
  have hh := Grid.sc_le (by decide +kernel :
    max (2*Sites.L*(1-61/100)) ((gamma+Sites.σ)*Column.theta+gamma*y/2) +
      48/100*(1-61/100)+gamma*y/2+Sites.omittedCost ≤ Column.R-73/1000)
  push_cast at hh
  norm_num only at hh ⊢
  exact hh

theorem lower_false (i : Fin L.m) (hz : 0.61 ≤ (L.trial i).z) :
    highLower L rx i = false := by
  have hh : ¬ exactRate L rx i ≤ 0.5 := by
    intro h
    have he := Grid.sc_le h
    rw [exactRate_cast,show ((0.5:ℚ):ℝ) = 0.5 by norm_num] at he
    linarith only [he,hz]
  exact decide_eq_false hh

theorem second_contact_upper (i : Fin L.m) (hz : 0.61 ≤ (L.trial i).z)
    (hs : highSecond L i = true) :
    residualContact L rx i + highCommon L rx i + (gamma:ℝ)*y/2 + Sites.omittedCost ≤
      (Sites.Bplus:ℝ)-0.073+((Column.R:ℝ)-0.073) := by
  have hl := lower_false L rx i hz
  have hn : ¬ usesLarge L rx i := fun h => Bool.false_ne_true (hl.symm.trans h.2.1)
  have hj : highJ3 L i ≤ 0.48*(1-0.61) :=
    (min_le_left ..).trans (by linarith only [hz])
  have hh := second_omission_rate
  rw [high_common_eq,ite_eq_left hs,highAdditional,ite_eq_left hs,hl,ite_eq_right Bool.false_ne_true,
    residualContact]
  split
  · rw [highZeroExtra,Sites.High.zeroExtra,hs,hl,largeClaim,ite_eq_right hn]
    simp only [Bool.false_eq_true,ite_false,ite_true,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
      show ((2:ℚ):ℝ) = 2 by norm_num,exactRate_cast]
    have hc := (le_max_left _ _).trans
      (show max (2*(Sites.L:ℝ)*(1-0.61)) (((gamma:ℝ)+Sites.σ)*Column.theta+(gamma:ℝ)*y/2) ≤
        (Column.R:ℝ)-0.073 -0.48*(1-0.61)-(gamma:ℝ)*y/2-Sites.omittedCost by linarith only [hh])
    have hL : (0:ℝ) ≤ Sites.L := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.L)
    linarith only [hc,hj,small_price_nn L i,mul_le_mul_of_nonneg_left hz hL]
  rw [highAssignedExtra,Sites.High.assignedExtra,hs,hl]
  simp only [Bool.false_eq_true,ite_false,ite_true,Rat.cast_mul,Rat.cast_add,
    show Sites.γ = gamma from rfl,show Sites.θ = Column.theta from rfl]
  have hc := le_max_right (2*(Sites.L:ℝ)*(1-0.61))
    (((gamma:ℝ)+Sites.σ)*Column.theta+(gamma:ℝ)*y/2)
  linarith only [hc,hj,hh,upperExtra_bound L rx i]

theorem multi_omission {w : Fin L.m → ℝ} (hw : WitnessDirections L w)
    (full : ∀ R, (L.localPlan R).Full) (i : Fin L.m) (h : highSingle L i)
    (h2 : 2 ≤ (L.step i).increase (L.site i)) (hz : 0.61 ≤ (L.trial i).z) :
    contactGap L rx i (w i) + (gamma:ℝ)*y/2 ≤ -(Sites.omittedCost:ℝ) -
      (((L.step i).increase (L.site i):ℝ)-2)*((Column.R:ℝ)-0.073) := by
  have hn : (L.step i).increase (L.site i) ≠ 0 := by omega
  have hg := mul_nonneg gamma_nn (witness_nn L hw i)
  have ht := Paths.Global.improvement_nn L i
  rw [contactGap,highSurplus,componentFees]
  by_cases hb : highSecond L i = false
  · have hm := (L.localPlan (L.site i)).multi_budget hx (L.in_plan i) hn
    change (Sites.W₀:ℝ) + (((L.step i).increase (L.site i):ℝ)-1)*((Column.R:ℝ)-0.073) +
      0.073*((L.step i).increase (L.site i):ℝ) ≤ siteY L L.sideCredit i at hm
    obtain ⟨h0,h1,_⟩ := first_secondary_claim L rx i h hb
    have hu : ¬ usesLarge L rx i := fun h => hn h.2.2.2.1
    rw [residualContact]
    split
    · rw [largeClaim,ite_eq_right hu]
      linarith only [hg,ht,hm,h0,small_price_nn L i,first_omission_rate]
    linarith only [hg,ht,hm,h1,upperExtra_bound L rx i,first_omission_rate]
  replace hb : highSecond L i = true := by
    cases he : highSecond L i with
    | false => exact (hb he).elim
    | true => rfl
  linarith only [hg,ht,high_second_funds L i (full _) hb,second_contact_upper L rx i hz hb]

end Reservations.Assembly
