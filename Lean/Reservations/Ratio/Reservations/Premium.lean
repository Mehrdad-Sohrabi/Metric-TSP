import Reservations.Secant

/-!
# Recovering premiums on alternate crossings

All values are in units of the positive price of a region. A draw of
total mass below one leaves the remaining probability on a null outcome.
Only the labels receiving positive mass need to lie in the interval.
-/

noncomputable section
namespace Reservations.Exterior.Score
open Finset
set_option maxHeartbeats 850000
variable {E : Type} [Fintype E]

structure Draw (E : Type) [Fintype E] (ρ : ℝ) where
  p : E → ℝ
  t : E → ℝ
  a : E → ℝ
  positive : ∀ i, 0 ≤ p i
  atMost : (∑ i, p i) ≤ 1
  rounded : ∀ i, 0 ≤ a i
  legal : ∀ i, 0 < p i → 0 ≤ t i ∧ t i ≤ ρ ∧ t i ≤ a i + ρ/1000000

namespace Draw
variable {ρ : ℝ} (d : Draw E ρ)

def mass := ∑ i, d.p i
def expense := ∑ i, d.p i * d.a i
def bonus (v : ℝ) := ∑ i, d.p i * max 0 (v-d.t i)

theorem mass_nn : 0 ≤ d.mass := sum_nonneg fun i _ => d.positive i
theorem expense_nn : 0 ≤ d.expense :=
  sum_nonneg fun i _ => mul_nonneg (d.positive i) (d.rounded i)
theorem bonus_nn (v : ℝ) : 0 ≤ d.bonus v :=
  sum_nonneg fun i _ => mul_nonneg (d.positive i) (le_max_left _ _)

theorem bonus_upper (v : ℝ) : d.bonus v ≤ max 0 v := by
  refine le_trans ?_ (mul_le_of_le_one_left (le_max_left _ _) d.atMost)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rcases (d.positive i).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_self _ (d.legal i h).1)) h.le

theorem bonus_lower (v : ℝ) : d.mass * (v-ρ) ≤ d.bonus v := by
  rw [mass,sum_mul]
  apply sum_le_sum
  intro i _
  rcases (d.positive i).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_sub_left (d.legal i h).2.1 v).trans (le_max_right _ _)) h.le

theorem bonus_rounded (v : ℝ) :
    d.mass * max 0 (v-ρ/1000000) ≤ d.bonus v + d.expense := by
  rw [mass,sum_mul,bonus,expense,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  rcases (d.positive i).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ h.le
  exact max_le (add_nonneg (le_max_left _ _) (d.rounded i))
    (by linarith only [(d.legal i h).2.2,le_max_right 0 (v-d.t i)])

theorem loss (w α Δ : ℝ) (hρ : 0 ≤ ρ) (hw : 0 ≤ w)
    (hΔ : 0 ≤ Δ) (hm : α ≤ d.mass+Δ) {v : ℝ} (hv : v ≤ w+ρ) :
    α * max 0 (v-ρ/1000000) ≤ d.bonus v + d.expense + Δ*(w+ρ) := by
  have h1 := mul_le_mul_of_nonneg_right hm (le_max_left 0 (v-ρ/1000000))
  have h2 := mul_le_mul_of_nonneg_left
    (max_le (add_nonneg hw hρ) (show v-ρ/1000000 ≤ w+ρ by linarith)) hΔ
  linarith only [h1,h2,d.bonus_rounded v]

def A (w σ : ℝ) (I k : ℕ) :=
  if I = 1 then w*(1+σ) + d.bonus (w+σ)
  else max 0 (2*w-4*ρ*k+2*σ)

def B (w σ : ℝ) (I k : ℕ) :=
  if I = 1 then w*(1+σ)
  else d.bonus (w-4*ρ*k)

theorem B_bounds {w σ : ℝ} (I k : ℕ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hr : 0 ≤ ρ)
    (hs : 0 ≤ σ) (hs' : I = 1 → σ ≤ ρ) :
    0 ≤ d.B w σ I k ∧ d.B w σ I k ≤ w+ρ := by
  unfold B
  split
  · rename_i h
    exact ⟨by positivity,by linarith only [hs' h,mul_le_of_le_one_left hs hw1]⟩
  · refine ⟨d.bonus_nn _,(d.bonus_upper _).trans (max_le (add_nonneg hw hr) ?_)⟩
    linarith only [hr,mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) k)]

theorem twoB {w σ : ℝ} {I : ℕ} (hi : I ≠ 1) (k : ℕ) (hr : 0 ≤ ρ)
    (hs : 0 ≤ σ) : 2*d.B w σ I k ≤ d.A w σ I k := by
  rw [A,B,ite_eq_right hi,ite_eq_right hi]
  have hb := d.bonus_upper (w-4*ρ*k)
  rcases le_total (w-4*ρ*k) 0 with h|h
  · rw [max_eq_left h] at hb
    exact le_trans (by linarith only [hb] : 2*d.bonus (w-4*ρ*k) ≤ 0) (le_max_left _ _)
  · rw [max_eq_right h] at hb
    refine le_trans ?_ (le_max_right _ _)
    linarith only [hb,hs,mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) k)]

theorem gap {w σ c α Δ : ℝ} (I k : ℕ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hr : 0 ≤ ρ)
    (hs : 0 ≤ σ) (hΔ : 0 ≤ Δ) (hm : α ≤ d.mass+Δ)
    (hc : c ≤ 1) (hc' : c ≤ 0 ∨ (ρ ≤ w ∧ c*w ≤ α*(w-ρ))) :
    (c-Δ)*d.B w σ I k ≤ d.A w σ I k - d.B w σ I k := by
  by_cases hi : I = 1
  · rw [A,B,ite_eq_left hi,ite_eq_left hi,add_sub_cancel_left]
    rcases hc' with h|⟨h1,h2⟩
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h,hΔ]) (by positivity))
        (d.bonus_nn _)
    have h3 : (c-Δ)*w ≤ d.mass*(w-ρ) := by
      linarith only [h2,mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h1),mul_nonneg hΔ hr]
    refine le_trans ?_ (d.bonus_lower _)
    linarith only [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1+σ),
      mul_le_mul_of_nonneg_left (show (w-ρ)*(1+σ) ≤ w+σ-ρ from
        by linarith only [mul_le_of_le_one_left hs hw1,mul_nonneg hr hs]) d.mass_nn]
  have hh := d.twoB (w := w) hi k hr hs
  have hb : 0 ≤ d.B w σ I k := by rw [B,ite_eq_right hi]; exact d.bonus_nn _
  linarith only [hh,mul_le_mul_of_nonneg_right (show c-Δ ≤ 1 by linarith) hb]

theorem gain_g {z σ lam : ℝ} (hs : 0 ≤ σ) (hl : lam ≤ 0.62) :
    g z + lam*σ ≤ max 0 (z+2*σ) := by
  unfold g
  have h := mul_le_mul_of_nonneg_right hl hs
  rcases le_total z 0 with hz|hz
  · rw [max_eq_left hz,max_eq_right (neg_nonneg.mpr hz)]
    linarith only [h,le_max_left 0 (z+2*σ),le_max_right 0 (z+2*σ)]
  · rw [max_eq_right hz,max_eq_left (neg_nonpos.mpr hz)]
    linarith only [h,hs,le_max_right 0 (z+2*σ)]

theorem paid {w σ U V α lam Δ : ℝ} (I k : ℕ)
    (hw : 0 ≤ w) (hr : 0 ≤ ρ) (he : ρ/1000000 ≤ w)
    (hs : 0 ≤ σ) (hs' : I = 1 → σ ≤ ρ) (hi : I = 1 → k = 0)
    (hu : 0 ≤ U) (hv : U ≤ V) (hv' : V ≤ 2*U)
    (hα : α ≤ 1) (hl : lam ≤ 0.62) (hla : lam ≤ α)
    (hΔ : 0 ≤ Δ) (hm : α ≤ d.mass+Δ) :
    7 * z7 w ρ α U V k + U*(lam*σ-d.expense-Δ*(w+ρ)) ≤
      (d.A w σ I k - d.B w σ I k)*U + d.B w σ I k*V := by
  have hv0 : 0 ≤ V := hu.trans hv
  by_cases h : I = 1
  · have hloss := d.loss w α Δ hr hw hΔ hm (v := w+σ) (by linarith only [hs' h])
    rw [max_eq_right (by linarith : 0 ≤ w+σ-ρ/1000000)] at hloss
    rw [A,B,ite_eq_left h,ite_eq_left h,hi h,z7,ite_eq_left rfl,max_eq_right (sub_nonneg.mpr he)]
    linarith only [mul_le_mul_of_nonneg_left hloss hu,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hla hs) hu,
      mul_nonneg (mul_nonneg hw hs) hv0]
  have ha : g (2*w-4*ρ*k)+lam*σ ≤ d.A w σ I k := by
    rw [A,ite_eq_right h]
    exact gain_g hs hl
  have hb : α * max 0 (w-4*ρ*k-ρ/1000000) ≤ d.B w σ I k + d.expense + Δ*(w+ρ) := by
    rw [B,ite_eq_right h]
    exact d.loss w α Δ hr hw hΔ hm (by linarith only [hr,mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) k)])
  have hc : 0 ≤ d.expense + Δ*(w+ρ) := add_nonneg d.expense_nn (mul_nonneg hΔ (add_nonneg hw hr))
  have hh : 7 * z7 w ρ α U V k ≤ U * g (2*w-4*ρ*k) +
      (V-U)*α*max 0 (w-4*ρ*k-ρ/1000000) := by
    by_cases hk : k = 0
    · subst k
      simp only [z7,g,ite_true,Nat.cast_zero,mul_zero,sub_zero,
        max_eq_right (show 0 ≤ 2*w by positivity),
        max_eq_left (show -(2*w) ≤ 0 by linarith),max_eq_right (sub_nonneg.mpr he)]
      have ha' : α*(w-ρ/1000000) ≤ w :=
        (mul_le_of_le_one_left (sub_nonneg.mpr he) hα).trans (by linarith)
      linarith only [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr ha')]
    · rw [z7,ite_eq_right hk]
      exact le_of_eq (by ring)
  linarith only [hh,mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hv),
    mul_nonneg (sub_nonneg.mpr hv') hc]

end Draw
end Reservations.Exterior.Score
