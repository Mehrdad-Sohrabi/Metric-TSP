import Reservations.CountTwoForm
import Reservations.CountTailPrice

/-!
# Charging the exceptional event to the first trial

The event uses probability at most d. For the large-mean bound, the
resulting increment 0.062·d fits within the slack due to P−m ≥ d.
At smaller means the 21 knot prices give the comparison directly.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Count
open PanelChart
set_option maxHeartbeats 2400000

def Low (v : Knot) : Prop :=
  2.61*(v.b/4+v.r^2/2) + (1-1*100/361)*priceAt v 3 ≤ 1-0.001

theorem all_low {t : Spec} (ht : t ∈ specs) : Low (decode t) := by
  simp only [specs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Low,decode,priceAt,price]

theorem low_mix {P m d H B C : ℝ} (hp : 2 ≤ P ∧ P ≤ 3.61) (hm : m ≤ 2.61)
    (hd : 0 ≤ d ∧ d ≤ 1) (hmd : m + d ≤ P) (hH : 0 ≤ H) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h₀ : H + 2.61*B ≤ 1-0.001) (h₁ : 2.61*C + (1-1*100/361)*H ≤ 1-0.001) :
    0.002 ≤ P - m*H - P*m*(B+d*(C-B)) := by
  have hp' : 0 ≤ P := by linarith [hp.1]
  have hpH : m*H ≤ P*((1-d*100/361)*H) := by
    have h : m ≤ P*(1-d*100/361) := by linarith only [hmd,mul_le_mul_of_nonneg_left hp.2 hd.1]
    linarith only [mul_le_mul_of_nonneg_right h hH]
  have hinc : 0 ≤ B+d*(C-B) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hd.2) hB,mul_nonneg hd.1 hC]
  have hcost : (1-d*100/361)*H+2.61*(B+d*(C-B)) ≤ 1-0.001 := by
    linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hd.2),
      mul_le_mul_of_nonneg_left h₁ hd.1]
  linarith only [hpH,mul_le_mul_of_nonneg_left hcost hp',hp.1,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hinc) hp']

theorem high_mix {P m d H B : ℝ} (hp : 2 ≤ P ∧ P ≤ 4) (hm : 0 ≤ m)
    (hd : 0 ≤ d) (hmd : m+d ≤ P) (h : 0.002 ≤ P-P*H-P*P*B) :
    0.002 ≤ P - m*H - P*m*(B+d*0.062) := by
  have hp' : 0 < P := by linarith [hp.1]
  have hl : 0.062 * P^2 ≤ 0.992 := by linarith only [pow_le_pow_left₀ hp'.le hp.2 2]
  have hm' : m ≤ P := by linarith
  have hi : 0.002 ≤ P - 0.062*P^2*m := by
    linarith only [mul_le_mul_of_nonneg_right hl hm,hm',hp.1]
  apply le_of_mul_le_mul_left _ hp'
  linarith only [mul_le_mul_of_nonneg_left h hm,mul_le_mul_of_nonneg_left hi
    (sub_nonneg.mpr hm'),mul_le_mul_of_nonneg_left hmd
      (mul_nonneg (sq_nonneg P) hm)]

theorem two_price {v : Knot} (hv : Mean.Safe v) (safe : SafePrice v) (low : Low v)
    {P m M d : ℝ} (hp : 2 ≤ P ∧ P ≤ 4) (hm : 0 ≤ m) (hd : 0 ≤ d ∧ d ≤ 1)
    (hmd : m+d ≤ P) (hp' : P ≤ max 2 (m+d)) (hl : m ≤ M + 0.01) :
    0.002 ≤ P-m*priceAt v P-P*m*(baseCost v M+d*(twoCost v M-baseCost v M)) := by
  have hr := hv.2.1.1
  have hb := hv.1.1
  by_cases h : 2.60 ≤ M
  · have h₀ := tail_price hv safe hp ⟨by linarith [hp.1],le_rfl⟩
      (by linarith [hp.2] : P ≤ 4+0.01)
    rw [twoCost,ite_eq_left h,add_sub_cancel_left]
    apply high_mix hp hm hd.1 hmd
    simpa only [baseCost,rate,ite_eq_left h,ite_eq_left (by norm_num : (2.60:ℝ) ≤ 4)]
      using h₀
  · have hu : P ≤ 3.61 := hp'.trans (max_le (by norm_num) (by linarith [hd.2]))
    have hH : priceAt v P ≤ priceAt v 3 := by
      unfold priceAt price
      rw [sub_self,max_self]
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr
        (hv.2.1.2.trans (by norm_num : (0.20:ℝ) ≤ 1))) hb) (le_max_left 0 (P-3))]
    have hpH := (Mean.price_range hv hp.2).1
    rw [twoCost,ite_eq_right h,baseCost,rate,ite_eq_right h]
    apply low_mix ⟨hp.1,hu⟩ (by linarith) hd hmd hpH (by positivity) (by positivity)
    · exact (add_le_add_left hH _).trans safe.2.2.1
    · unfold Low at low
      linarith only [hH,low]

end Reservations.Exterior.CertKernel.Count
