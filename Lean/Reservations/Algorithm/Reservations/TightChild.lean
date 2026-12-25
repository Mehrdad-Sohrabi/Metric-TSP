import Reservations.TightCut

/-!
# Small parent excess with the full nonmixed coefficient

At excess at most 0.020 all candidate masses are covered. The cut
mean decrease is the only deduction required. This uses the same
nine-position comparison with no extra ancestor allowance.
-/
noncomputable section
namespace Reservations.Exterior.Single
open Incidence
set_option maxHeartbeats 1200000

def tightWidth (b : ℝ) := if b ≤ 0.38 then (0.819:ℝ) else if b ≤ 0.50 then 0.81 else 0.70

def tightPay (b : ℝ) := 0.4913-rate b

theorem tightPay_pos {p b : ℝ} (hp : 2 ≤ p) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ 0.4912-rate b ∧ 0.4912-rate b ≤ tightPay b-1/1000000/p := by
  have h1 : 1/1000000/p ≤ 0.0001 := by
    rw [div_le_iff₀ (by linarith : 0 < p)]
    linarith
  unfold tightPay
  exact ⟨by linarith only [(rate_bounds hb hb').2],by linarith⟩

theorem tight_fee {b : ℝ} (h : 0 ≤ b) (hu : b ≤ 1) :
    0.178*tau paperPolicy.θ b ≤ b * (0.99 * ((0.4912-rate b)*(tightWidth b*(1-b)))) := by
  by_cases hb : b ≤ 0.366
  · have hq : 0.34657 ≤ 0.4912-rate b := by
      rw [rate,ite_eq_left (by linarith : b ≤ 0.60)]
      linarith
    have hs : 0.819*0.634 ≤ tightWidth b*(1-b) := by
      rw [tightWidth,ite_eq_left (by linarith : b ≤ 0.38)]
      linarith
    have h' := mul_le_mul hq hs (by norm_num) (by linarith)
    linarith only [h,show tau paperPolicy.θ b ≤ b from min_le_left _ _,
      mul_le_mul_of_nonneg_left h' h]
  have hn : 0.366 ≤ b := le_of_not_ge hb
  have ht : tau paperPolicy.θ b ≤ 0.577*(1-b) := by
    refine le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hu))
    norm_num [paperPolicy,odds,Column.theta]
  have h1 : 0.178*0.577 ≤ b*0.99*(0.4912-rate b)*tightWidth b := by
    by_cases h2 : b ≤ 0.38
    · rw [tightWidth,ite_eq_left h2,rate,ite_eq_left (by linarith : b ≤ 0.60)]
      linarith only [hn,mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h2)]
    rw [tightWidth,ite_eq_right h2]
    by_cases h3 : b ≤ 0.50
    · rw [ite_eq_left h3,rate,ite_eq_left (by linarith : b ≤ 0.60)]
      have hh := le_of_not_ge h2
      linarith only [hh,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h3)]
    rw [ite_eq_right h3,rate]
    split
    · rename_i h4
      have hh := le_of_not_ge h3
      linarith only [hh,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h4)]
    · rename_i h4
      have hh := le_of_not_ge h4
      linarith only [hh,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hu)]
  linarith only [ht,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hu)]

theorem tight_width {b e d ρ : ℝ} (hb : b ≤ 1) (he : e ≤ 0.02) (hd : d ≤ 0.284)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 0.0725) :
    tightWidth b*(1-b) ≤ max ((1-b)*(b-(e+d)/2)) (1-b-2*ρ*(1-b+(e+d)/2)) := by
  have h1 := mul_le_mul_of_nonneg_left (show 1-b+(e+d)/2 ≤ 1-b+0.152 by linarith) hr
  have h2 := mul_le_mul_of_nonneg_right hr' (show 0 ≤ 1-b+0.152 by linarith)
  unfold tightWidth
  split
  · exact le_trans (by linarith) (le_max_right _ _)
  split
  · exact le_trans (by linarith) (le_max_right _ _)
  rcases le_total b 0.852 with h|h
  · exact le_trans (by linarith) (le_max_right _ _)
  · rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hb)) (le_max_left _ _)

theorem tight_child {p b m r t a : ℝ} (hp : 2 ≤ p) (ha : 0.99 ≤ a)
    (hm : 0 ≤ m) (hm' : m ≤ b) (hb : b ≤ 1) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (price : 2*t*(tightWidth b*(1-b)) ≤ r) :
    (2*t)*(0.178*tau paperPolicy.θ b - 0.178*(b-m)) ≤
      a * (m*((tightPay b - 1/1000000/p)*r)) := by
  have hb0 := hm.trans hm'
  have hs : 0 ≤ 2*t := by positivity
  let f := 0.99*((0.4912-rate b)*(tightWidth b*(1-b)))
  have hbal : 0.178*tau paperPolicy.θ b - 0.178*(b-m) ≤ m*f := by
    by_cases hh : 0.178 ≤ f
    · linarith only [mul_le_mul_of_nonneg_left hh hm,
        show tau paperPolicy.θ b ≤ b from min_le_left _ _]
    have ht : 0.178*tau paperPolicy.θ b ≤ b*f := tight_fee hb0 hb
    linarith only [ht,mul_le_mul_of_nonneg_left (le_of_not_ge hh) (sub_nonneg.mpr hm')]
  obtain ⟨hh,hq⟩ := tightPay_pos hp hb0 hb
  have h2 := (mul_le_mul_of_nonneg_left price hh).trans (mul_le_mul_of_nonneg_right hq hr)
  have h3 := mul_le_mul_of_nonneg_left h2 hm
  have h4 := mul_le_mul_of_nonneg_right ha (mul_nonneg hm (mul_nonneg (hh.trans hq) hr))
  unfold f at hbal
  linarith only [mul_le_mul_of_nonneg_left hbal hs,h3,h4]

end Reservations.Exterior.Single
