import Reservations.PairBudget
import Mathlib.Tactic

/-! # The fixed-credit inequalities for all real rates, Section 9 -/
noncomputable section
namespace Reservations.PairBudget
open Column
set_option maxHeartbeats 1000000

def lowPayment : Rat := 0.4*P
def highPayment : Rat := 24.55
def lowRate : Rat := 1/v + b/t
def highRate : Rat := 1/v
def factor : Rat := 1-u/rho

theorem fixed_test :
    0 < u ∧ u < rho ∧ 0 < f ∧ 0 < fH ∧
    0 ≤ lowPayment ∧ 0 ≤ highPayment ∧
    0 ≤ lowRate ∧ 0 ≤ highRate ∧ 0 < factor ∧
    (1-f)*lowRate ≤ lowPayment*f*factor ∧
    highRate ≤ highPayment*fH*factor := by decide +kernel

theorem clipping_factor {π : ℝ} (hπ : 0 ≤ π) (hle : π ≤ (rho:ℝ)) :
    (factor:ℝ)*((rho:ℝ)-π) ≤ (rho:ℝ) - max π (u:ℝ) := by
  have hr : 0 < (rho:ℝ) := by exact_mod_cast (fixed_test.1.trans fixed_test.2.1)
  have hp : 0 < (u:ℝ) := by exact_mod_cast fixed_test.1
  have hq : (u:ℝ) < rho := by exact_mod_cast fixed_test.2.1
  unfold factor
  push_cast
  rcases le_total (u:ℝ) π with h|h
  · rw [max_eq_left h]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hle)
      (sub_le_self _ (div_nonneg hp.le hr.le))
  · rw [max_eq_right h]
    field_simp
    nlinarith

theorem premium {z x π : ℝ} {a k : Rat}
    (ha : 0 ≤ a) (_hk : 0 ≤ k) (hz : 0 ≤ z)
    (cover : x*(k:ℝ) ≤ (a:ℝ)*z*(factor:ℝ)) (hπ : 0 ≤ π) (hle : π ≤ (rho:ℝ)) :
    x*(k:ℝ)*(rho:ℝ) ≤ (a:ℝ)*z*((rho:ℝ)-max π (u:ℝ)) + x*(k:ℝ)*π := by
  have hp : 0 ≤ (a:ℝ)*z := mul_nonneg (by exact_mod_cast ha) hz
  have h : x*(k:ℝ)*((rho:ℝ)-π) ≤ (a:ℝ)*z*((rho:ℝ)-max π (u:ℝ)) :=
    (mul_le_mul_of_nonneg_right cover (sub_nonneg.mpr hle)).trans
    (by rw [mul_assoc ((a:ℝ)*z)]; exact mul_le_mul_of_nonneg_left (clipping_factor hπ hle) hp)
  linarith

theorem low_credit {z x outside π : ℝ} (hz : (f:ℝ) ≤ z) (hO : 0 ≤ outside)
    (mass : x+outside = 1-z) (hπ : 0 ≤ π) (hle : π ≤ (rho:ℝ)) :
    (rho:ℝ)/v*(1-z) + (rho:ℝ)*b/t*x ≤
    (lowPayment:ℝ)*z*((rho:ℝ)-max π (u:ℝ)) +
      x*π/(v:ℝ)+(b:ℝ)/t*(x*π)+(rho:ℝ)/v*outside := by
  obtain ⟨_,_,hf,_,ha,_,hk,_,hp,ht,_⟩ := fixed_test
  have ha' : 0 ≤ (lowPayment:ℝ) := by exact_mod_cast ha
  have hk' : 0 ≤ (lowRate:ℝ) := by exact_mod_cast hk
  have hp' : 0 ≤ (factor:ℝ) := by exact_mod_cast hp.le
  have test : (1-(f:ℝ))*(lowRate:ℝ) ≤ (lowPayment:ℝ)*f*factor := by exact_mod_cast ht
  have h := premium ha hk (le_trans (by exact_mod_cast hf.le) hz)
    ((mul_le_mul_of_nonneg_right (show x ≤ 1-(f:ℝ) by linarith) hk').trans
      (test.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz ha') hp'))) hπ hle
  unfold lowRate at h
  push_cast at h
  rw [← mass]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem high_credit {z x outside π : ℝ} (hz : (fH:ℝ) ≤ z) (hO : 0 ≤ outside)
    (mass : x+outside = 1-z) (hπ : 0 ≤ π) (hle : π ≤ (rho:ℝ)) :
    (rho:ℝ)/v*(1-z) ≤
    (highPayment:ℝ)*z*((rho:ℝ)-max π (u:ℝ)) +
      x*π/(v:ℝ)+(rho:ℝ)/v*outside := by
  obtain ⟨_,_,_,hf,_,ha,_,hk,hp,_,ht⟩ := fixed_test
  have ha' : 0 ≤ (highPayment:ℝ) := by exact_mod_cast ha
  have hk' : 0 ≤ (highRate:ℝ) := by exact_mod_cast hk
  have hp' : 0 ≤ (factor:ℝ) := by exact_mod_cast hp.le
  have hz' : 0 ≤ z := le_trans (by exact_mod_cast hf.le) hz
  have test : (highRate:ℝ) ≤ (highPayment:ℝ)*fH*factor := by exact_mod_cast ht
  have h := premium ha hk hz'
    ((mul_le_of_le_one_left hk' (show x ≤ 1 by linarith)).trans
      (test.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz ha') hp'))) hπ hle
  unfold highRate at h
  push_cast at h
  rw [← mass]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end Reservations.PairBudget
