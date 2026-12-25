import Reservations.SiteHighTargets

/-! # Room above the zero-assignment target on the lower second branch -/
namespace Reservations.Sites.High
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

theorem lower_second_three {z : ℚ} (hz : z ≤ 0.5) {k : ℕ} (hk : 3 ≤ k) :
    0.233 + zero true true z ≤ actual k true true z := by
  have hb : 0.233 + zero true true 0.5 ≤ three true true 0.5 := by decide +kernel
  have hc : 0 ≤ cQ-r/3 := by decide +kernel
  rw [actual,ite_eq_right (by omega : k ≠ 0),ite_eq_right (by omega : ¬k ≤ 2)]
  simp only [zero,zeroExtra,three,assignedExtra,capacity,ite_true] at hb ⊢
  linarith only [hb,mul_nonneg hc (sub_nonneg.mpr hz)]

end Reservations.Sites.High

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 2900000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

private theorem fee_zero_target (i : Fin L.m) (h : highSingle L i) :
    0.000000200 < allowance L i - (cQ:ℝ)*chi*(L.excess i+min (L.excess i) 2) -
      highA L i*((highM L rx i:ℝ)+L.excess i) - (Sites.c:ℝ)*highM L rx i +
      highCommon L rx i + (Sites.High.actual 0 (highLower L rx i) (highSecond L i) (exactRate L rx i):ℝ) + highImprovement L rx i := by
  have hz : Sites.fH ≤ exactRate L rx i := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactRate_cast]
    exact h.1
  have hu : exactRate L rx i ≤ 1 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactRate_cast,Rat.cast_one]
    exact rate_ceiling L i
  have hE : 0 ≤ exactSmall L rx i + exactLarge L rx i := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero,exactTotal_cast]
    rw [← small_add_large]
    exact add_nonneg (high_small_nn L i) (high_large_nn L i)
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans h.1
  have ht := (Rat.cast_lt (K := ℝ)).mpr
    (Sites.High.high_target 0 (highSecond L i) _ _ hz hu hE)
  have hm : Sites.High.capacity (highSecond L i) (exactRate L rx i) = highM L rx i := rfl
  rw [hm,show ((0.000000200:ℚ):ℝ) = 0.000000200 by norm_num] at ht
  rw [allowance_eq_scAllow,sc_lowAllowance L i hk,add_zero]
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,site_balance_cast,high_alpha_cast hu,
    Rat.cast_min] at ht
  have het := exactTotal_cast L rx i
  rw [Rat.cast_add] at het
  rw [het,exactRate_cast,show ((2:ℚ):ℝ) = 2 by norm_num] at ht
  exact ht


theorem fee_three_target (i : Fin L.m) (h : highSingle L i)
    (hs : highSecond L i = true) (many : 3 ≤ highCount L i) (hz : (L.trial i).z ≤ 0.5) :
    0.233 + 0.000000200 ≤ allowance L i -
      (cQ:ℝ)*chi*(L.excess i+min (L.excess i) 2) -
      highA L i*((highM L rx i:ℝ)+L.excess i) - (Sites.c:ℝ)*highM L rx i +
      highCommon L rx i + highActual L rx i + highImprovement L rx i := by
  have ht := fee_zero_target L rx i h
  have low : exactRate L rx i ≤ 0.5 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactRate_cast,show ((0.5:ℚ):ℝ) = 0.5 by norm_num]
    exact hz
  have hl : highLower L rx i = true := decide_eq_true low
  have hd := Grid.sc_le (Sites.High.lower_second_three low many)
  have he : Sites.High.actual 0 true true (exactRate L rx i) =
      Sites.High.zero true true (exactRate L rx i) := by rw [Sites.High.actual,ite_eq_left rfl]
  rw [Rat.cast_add,show ((0.233:ℚ):ℝ) = 0.233 by norm_num] at hd
  rw [hl,hs,he] at ht
  rw [highActual,hl,hs]
  linarith only [ht,hd]

end Reservations.Assembly
