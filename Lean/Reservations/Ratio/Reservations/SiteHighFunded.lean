import Reservations.SiteHighCommon

/-! # Separating the funded and outstanding high-site credits (§12)
Only branch two at the upper rates and with exactly one nonprincipal
component can still need a payment for J₃. The surplus is kept explicit,
so it remains available for other terms of the same comparison.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
set_option maxHeartbeats 1900000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def highJ3 (i : Fin L.m) :=
  min (0.48*(1-(L.trial i).z))
    ((d:ℝ)*Column.theta - 2*(Sites.L:ℝ)*(1-(L.trial i).z))

def highAdditional (i : Fin L.m) :=
  if highSecond L i then (if highLower L rx i then 0 else highJ3 L i) else 0

def highOutstanding (i : Fin L.m) :=
  if (L.step i).increase (L.site i) = 1 then highAdditional L rx i else 0

def componentFees (i : Fin L.m) := 0.073*((L.step i).increase (L.site i):ℝ)

theorem high_common_eq (i : Fin L.m) :
    highCommon L rx i =
      if highSecond L i then (Sites.Bplus:ℝ)-0.073+highAdditional L rx i else highJ L i := by
  have hfee : (Sites.fee:ℝ) = 0.073 := by norm_num [Sites.fee]
  have h48 : ((0.48:ℚ):ℝ) = 0.48 := by norm_num
  rw [highCommon,Sites.High.common]
  by_cases hh : highSecond L i = true
  · rw [highAdditional,ite_eq_left hh,ite_eq_left hh,ite_eq_left hh]
    split <;> simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_min,Rat.cast_mul,Rat.cast_zero,
      Rat.cast_one,h48,show ((2:ℚ):ℝ) = 2 by norm_num,hfee,exactRate_cast,highJ3]
    rfl
  · rw [ite_eq_right hh,ite_eq_right hh]
    simp only [Rat.cast_sub,Rat.cast_min,Rat.cast_mul,Rat.cast_one,exactRate_cast,highJ]
    rfl

theorem high_second_funds (i : Fin L.m) (full : (L.localPlan (L.site i)).Full)
    (hh : highSecond L i = true) :
    (Sites.Bplus:ℝ) + (((L.step i).increase (L.site i):ℝ)-1)*(Column.R:ℝ) ≤
      siteY L L.sideCredit i := by
  let q := L.localPlan (L.site i)
  let s := L.step i
  let R := L.site i
  have hs := L.in_plan i
  have hc := q.branch_strong hx full hs hh
  have hp := q.strong_budget hx hs hc
  obtain ⟨hR,hd,hw,_⟩ := Bands.Region.Schedule.paper_secondary_rates
  have hd0 : 0 ≤ Incidence.paperRates.d := by linarith only [hR,hd]
  have ha := mul_nonneg hd0 (sub_nonneg.mpr (q.bounded hx hs).2)
  have hm := mul_nonneg Incidence.paperRates.b₁_nn (q.high_bounds hx hs).1
  have hb : (s.trial x).b ≤ Incidence.paperRates.θ := (q.selected s hs).eligible.2.1
  have ht := mul_nonneg (show 0 ≤ 2*Incidence.paperRates.d + Incidence.paperRates.ω by
    linarith only [hd0,hw]) (sub_nonneg.mpr hb)
  change (Sites.Bplus:ℝ) + ((s.increase R:ℝ)-1)*Incidence.paperRates.R ≤ q.incidencePay hx s
  dsimp only [s,R]
  dsimp only [s] at ht
  linarith only [hp,ha,hm,ht]

theorem high_extra_covered (i : Fin L.m) (full : (L.localPlan (L.site i)).Full)
    (hh : highSecond L i = true) :
    highAdditional L rx i ≤ (((L.step i).increase (L.site i):ℝ)-1)*((Column.R:ℝ)-0.073)
      + highOutstanding L rx i := by
  have h1 : (L.step i).increase (L.site i) ≠ 0 := by
    intro hz
    let q := L.localPlan (L.site i)
    have hc := q.branch_strong hx full (L.in_plan i) hh
    exact zero_ne_one ((q.sideCredit_primary hx (L.in_plan i) hz).symm.trans hc)
  rw [highOutstanding]
  split
  next h => rw [h,Nat.cast_one,sub_self,zero_mul,zero_add]
  next h =>
    have h2 : (2:ℝ) ≤ (L.step i).increase (L.site i) := by
      exact_mod_cast (show 2 ≤ (L.step i).increase (L.site i) by omega)
    have hR : (0.48:ℝ) ≤ (Column.R:ℝ)-0.073 := by
      have h := Grid.sc_le (by decide +kernel : 48/100 ≤ Column.R-73/1000)
      push_cast at h
      linarith only [h]
    have hm := mul_le_mul_of_nonneg_right
      (show 1 ≤ ((L.step i).increase (L.site i):ℝ)-1 by linarith only [h2])
      (show 0 ≤ (Column.R:ℝ)-0.073 by linarith only [hR])
    have hz : 0 ≤ (L.trial i).z := Incidence.paperPolicy.nonneg.trans (L.valid i).2.2.2
    have hj : highJ3 L i ≤ 0.48*(1-(L.trial i).z) := min_le_left _ _
    rw [highAdditional,ite_eq_left hh]
    split <;> linarith only [hm,hR,hz,hj]

theorem high_common_paid (i : Fin L.m) (full : (L.localPlan (L.site i)).Full) :
    highCommon L rx i + componentFees L i ≤ siteY L L.sideCredit i +
      Paths.Global.improvement L i + highOutstanding L rx i := by
  rw [high_common_eq,componentFees]
  have hpos := Paths.Global.improvement_nn L i
  split
  next hh =>
    linarith only [hpos,high_second_funds L i full hh,high_extra_covered L rx i full hh]
  next hh =>
    have hzero : highOutstanding L rx i = 0 := by
      simp [highOutstanding,highAdditional,hh]
    rw [hzero,add_zero]
    by_cases hp : (L.step i).increase (L.site i) = 0
    · have hu : (Sites.ω:ℝ)*(L.trial i).b ≤ siteY L L.sideCredit i :=
        (L.localPlan _).primary_covers_b hx (L.in_plan i) hp
      rw [hp,Nat.cast_zero,mul_zero,add_zero]
      linarith only [hu,(high_J_bound L i).1]
    · have hu : 0.073*((L.step i).increase (L.site i):ℝ)+(Column.B:ℝ)/v ≤
          siteY L L.sideCredit i := (L.localPlan _).secondary_covers_J hx (L.in_plan i) hp
      linarith only [hu,hpos,(high_J_bound L i).2]

def highSurplus (i : Fin L.m) :=
  siteY L L.sideCredit i + Paths.Global.improvement L i + highOutstanding L rx i -
    (highCommon L rx i + componentFees L i)

theorem highSurplus_nn (i : Fin L.m) (full : (L.localPlan (L.site i)).Full) :
    0 ≤ highSurplus L rx i := sub_nonneg.mpr (high_common_paid L rx i full)

theorem net_high_row (i : Fin L.m) (p : ℝ) :
    highRow L rx i p - Paths.Global.improvement L i =
      highSmallRow L rx i p + highImprovement L rx i + highOutstanding L rx i -
      componentFees L i - highSurplus L rx i - highUnused L rx i -
      highExteriorExtra L i - 0.000000200 := by
  rw [highRow,highSurplus]
  ring

end Reservations.Assembly
