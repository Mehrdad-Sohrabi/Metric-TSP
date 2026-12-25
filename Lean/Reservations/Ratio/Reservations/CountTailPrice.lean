import Reservations.CountTailBound

/-!
# The single-count cost at the 21 positive endpoints
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Count
open PanelChart
set_option maxHeartbeats 2500000

def SafePrice (v : Knot) : Prop :=
  v.a ≤ 1 ∧ 0.20 ≤ v.b ∧
  priceAt v 3 + 2.61*(v.b*(3/16)+v.r^3/3) ≤ 1-0.001 ∧
  priceAt v 3 + 3*(v.b*(1/6)+v.r^3/3) ≤ 1-0.001 ∧
  priceAt v 4 + 4*(v.b*(1/6)+v.r^3/3) ≤ 1-0.0006

theorem prices {t : Spec} (ht : t ∈ specs) : SafePrice (decode t) := by
  simp only [specs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [SafePrice,decode,priceAt,price]

theorem tail_price {v : Knot} (hv : Mean.Safe v) (safe : SafePrice v)
    {P m M : ℝ} (hp : 2 ≤ P ∧ P ≤ 4) (hm : 0 ≤ m ∧ m ≤ P) (hl : m ≤ M + 0.01) :
    0.002 ≤ P - m*priceAt v P - P*m*(v.b*rate M + v.r^3/3) := by
  obtain ⟨hp₀,hp₁⟩ := hp
  have hr := hv.2.1.1
  obtain ⟨ha,hb,h₃,h₃',h₄⟩ := safe
  have hb' : 0 ≤ v.b := hv.1.1
  have hr' : 0 ≤ 1-v.r := by linarith [hv.2.1.2]
  have hH₀ := (Mean.price_range hv hp₁).1
  have hH : priceAt v P ≤ priceAt v 3 := by
    unfold priceAt price
    rw [sub_self,max_self]
    linarith only [mul_nonneg (mul_nonneg hr' hb') (le_max_left 0 (P-3))]
  have hH₁ := mul_le_mul_of_nonneg_right hm.2 hH₀
  have hp' : 0 ≤ P := by linarith
  by_cases h : 2.60 ≤ M
  · rw [rate,ite_eq_left h]
    let B := v.b*(1/6)+v.r^3/3
    have hB : 0 ≤ B := by unfold B;positivity
    have hmb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm.2 hB) hp'
    rcases le_total P 3 with h₀|h₀
    · have h₅ : priceAt v P + P*B ≤ 1-0.001 := by
        exact (add_le_add hH (mul_le_mul_of_nonneg_right h₀ hB)).trans h₃'
      unfold B at h₅ hmb
      linarith only [hH₁,hmb,hp₀,mul_le_mul_of_nonneg_left h₅ hp']
    · have h₅ : priceAt v P + P*B ≤ 1-0.0006 - 0.001*(4-P) := by
        have hm₀ : 0.001 ≤ B-0.16*(1-v.r)*v.b := by
          unfold B
          linarith only [hb,mul_nonneg hr hb',show 0 ≤ v.r^3 by positivity]
        unfold priceAt price at h₄ ⊢
        rw [max_eq_right (sub_nonneg.mpr h₀)]
        rw [max_eq_right (by norm_num : (0:ℝ) ≤ 4-3)] at h₄
        have hmul := mul_le_mul_of_nonneg_left hm₀ (sub_nonneg.mpr hp₁)
        unfold B at hmul ⊢
        linarith only [h₄,hmul]
      unfold B at h₅ hmb
      linarith only [hH₁,hmb,hp₁,mul_le_mul_of_nonneg_left h₅ hp',
        mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr hp₁)]
  · rw [rate,ite_eq_right h]
    have h₀ : m ≤ 2.61 := by linarith
    have h₅ : priceAt v P + m*(v.b*(3/16)+v.r^3/3) ≤ 1-0.001 :=
      (add_le_add hH (mul_le_mul_of_nonneg_right h₀ (by positivity))).trans h₃
    linarith only [hH₁,hp₀,mul_le_mul_of_nonneg_left h₅ hp']

end Reservations.Exterior.CertKernel.Count
