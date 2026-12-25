import Reservations.SiteFirstDirect

/-! # First-branch demands bounded by 0.640 for the secondary payment. -/
namespace Reservations.Sites.High
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200

theorem secondary_claim (z : ℚ) (hz : fH ≤ z) (hu : z ≤ 1) :
    let a := decide (z ≤ 0.5)
    zeroExtra a false z + common a false z ≤ 0.640 ∧
    assignedExtra a false z + γ*y/2 + common a false z ≤ 0.640 ∧
    assignedExtra a false z + γ*y/2 ≤ d*z := by
  obtain ⟨h0,h1,h2,_⟩ := firstBranch
  have hw : 0 ≤ ω := by decide +kernel
  have hg : 0 ≤ γ := by decide +kernel
  have hd : 0 ≤ d := by decide +kernel
  have hj : common (decide (z ≤ 0.5)) false z ≤ ω*(z-fH) := by
    exact mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hw
  have hk : common (decide (z ≤ 0.5)) false z ≤ B/v := by
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hw).trans_eq
      (by decide +kernel : ω*h = B/v)
  have ha : assignedExtra (decide (z ≤ 0.5)) false z + γ*y/2 ≤ (γ/2+0.12)*(1-fH)+γ*y/2 := by
    have ha := mul_le_mul_of_nonneg_left (sub_le_sub_left hz (1:ℚ)) hg
    simp only [assignedExtra,Bool.false_eq_true,ite_false]
    split <;> linarith only [ha,hz,hu]
  refine ⟨?_,?_,(ha.trans (h2.le.trans (min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_left hz hd)⟩
  · by_cases hl : z ≤ 0.5
    · have he := mul_le_mul_of_nonneg_right (h1.le.trans (min_le_left _ _)) (sub_nonneg.mpr hz)
      have hh := (max_le_iff.mp h0.le).1
      simp only [zeroExtra,Bool.false_eq_true,ite_false,decide_eq_true hl,ite_true]
      rw [decide_eq_true hl] at hj
      linarith only [he,hh,hj]
    have he := mul_le_mul_of_nonneg_right
      (h1.le.trans ((min_le_right _ _).trans (min_le_left _ _))) (sub_nonneg.mpr (not_le.mp hl).le)
    have hh := (max_le_iff.mp h0.le).2
    have hc : capped (γ*(1-z)/2) ≤ γ*(1-z)/2 := (min_le_right _ _).trans (min_le_left _ _)
    simp only [zeroExtra,Bool.false_eq_true,ite_false,decide_eq_false hl]
    rw [decide_eq_false hl] at hj
    linarith only [he,hh,hj,hc]
  · have hb := ha.trans (h2.le.trans (min_le_left _ _))
    linarith only [hb,hk]

end Reservations.Sites.High

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Incidence Bands.Region.Schedule
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem first_secondary_claim (i : Fin L.m) (h : highSingle L i) (hs : highSecond L i = false) :
    highZeroExtra L rx i + highCommon L rx i ≤ 0.640 ∧
    highAssignedExtra L rx i + (gamma:ℝ)*y/2 + highCommon L rx i ≤ 0.640 ∧
    highAssignedExtra L rx i + (gamma:ℝ)*y/2 ≤ paperRates.d*(L.trial i).z := by
  have hz : Sites.fH ≤ exactRate L rx i := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactRate_cast]
    exact h.1
  have hu : exactRate L rx i ≤ 1 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactRate_cast,Rat.cast_one]
    exact rate_ceiling L i
  obtain ⟨h1,h2,h3⟩ := Sites.High.secondary_claim (exactRate L rx i) hz hu
  replace h1 := Grid.sc_le h1
  replace h2 := Grid.sc_le h2
  replace h3 := Grid.sc_le h3
  simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_div,show ((2:ℚ):ℝ) = 2 by norm_num,
    exactRate_cast,show ((0.640:ℚ):ℝ) = 0.640 by norm_num] at h1 h2 h3
  simp only [highZeroExtra,highCommon,highAssignedExtra,hs,highLower]
  exact ⟨h1,h2,h3⟩

end Reservations.Assembly
