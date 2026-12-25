import Reservations.CloudWallDiscount
import Reservations.CloudWallTall

/-! Sum of incoming charges with two distinguished poles. The sum of
the two excess rates over the off-pole rate is bounded even when one
or both pole children are absent from the regional candidate list. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 5000

def surplusRate (z p : ℝ) (a : Prop) := max 0 (min 0.107 (1.85*p) - bRate z a)

private theorem rate_budget {z p q e : ℝ} (hz : 0 ≤ z) (small : z ≤ 0.115) (he : 0 ≤ e)
    (hpq : p+q ≤ z) (a : Prop) :
    baseRate z a*e + surplusRate z p a*(e/2) + surplusRate z q a*(e/2) ≤
    s0*e - savingRate z a*(e/2) := by
  rw [baseRate,ite_eq_left small,savingRate,ite_eq_left small]
  have right := (b_bounds hz small a).2
  rw [max_eq_right (le_min (by linarith : 0 ≤ 0.214-1.85*z) (sub_nonneg.mpr right))]
  have cap : surplusRate z p a + surplusRate z q a +
      min (0.214-1.85*z) (0.107-bRate z a) ≤ 0.214-2*bRate z a := by
    have a1 := min_le_left (0.107:ℝ) (1.85*p)
    have a2 := min_le_left (0.107:ℝ) (1.85*q)
    have b1 := min_le_right (0.107:ℝ) (1.85*p)
    have b2 := min_le_right (0.107:ℝ) (1.85*q)
    have h1 := min_le_left (0.214-1.85*z) (0.107-bRate z a)
    have h2 := min_le_right (0.214-1.85*z) (0.107-bRate z a)
    unfold surplusRate
    rcases le_total 0 (min 0.107 (1.85*p)-bRate z a) with l|l <;>
      rcases le_total 0 (min 0.107 (1.85*q)-bRate z a) with r|r
    · rw [max_eq_right l,max_eq_right r];linarith only [b1,b2,h1,hpq]
    · rw [max_eq_right l,max_eq_left r];linarith only [a1,h2]
    · rw [max_eq_left l,max_eq_right r];linarith only [a2,h2]
    rw [max_eq_left l,max_eq_left r];linarith only [h2,right]
  linarith only [mul_le_mul_of_nonneg_right cap he]

def sideRate (z b : ℝ) (a off : Prop) :=
  if off then baseRate z a else poleRate b

variable {ι κ : Type} (S : Finset ι) (f : ι → κ) (U V : κ) (v b : ι → ℝ)

private theorem one_extra (hf : Function.Injective f) {r e : ℝ} (hr : 0 ≤ r)
    (he : 0 ≤ e) (hv : ∀ i ∈ S, 2*v i ≤ e) :
    (∑ i ∈ S, if f i = U then r*v i else 0) ≤ r*(e/2) := by
  by_cases has : ∃ i ∈ S, f i = U
  · obtain ⟨i,hi,eq⟩ := has
    rw [sum_eq_single_of_mem i hi,ite_eq_left eq]
    · exact mul_le_mul_of_nonneg_left (by linarith only [hv i hi]) hr
    intro j _ ne
    exact ite_eq_right fun h => ne (hf (h.trans eq.symm))
  rw [sum_eq_zero (fun i hi => ite_eq_right (fun h => has ⟨i,hi,h⟩))]
  exact mul_nonneg hr (by linarith)

theorem incoming_cost (hf : Function.Injective f) {z e p q : ℝ} (a : Prop)
    (hz : 0 ≤ z) (he : 0 ≤ e) (hpq : p+q ≤ z)
    (hp : ∀ i ∈ S, f i = U → 1-b i ≤ p) (hq : ∀ i ∈ S, f i = V → 1-b i ≤ q)
    (hb : ∀ i ∈ S, b i ≤ 1) (hv : ∀ i ∈ S, 0 ≤ v i ∧ 2*v i ≤ e)
    (total : ∑ i ∈ S, v i ≤ e) :
    ∑ i ∈ S, sideRate z (b i) a (f i ≠ U ∧ f i ≠ V)*v i ≤ s0*e-savingRate z a*(e/2) := by
  have hn := fun i hi => (hv i hi).1
  have hc := fun i hi => (hv i hi).2
  have short : z ≤ 0.115 ∨ 0.115 < z := le_or_gt _ _
  rcases short with small|large
  case inr =>
    simp only [savingRate,ite_eq_right (not_le.mpr large),zero_mul,sub_zero]
    refine le_trans (b:=∑ i ∈ S, s0*v i) (sum_le_sum fun i hi => ?_) ?_
    · exact mul_le_mul_of_nonneg_right (by
        unfold sideRate
        split
        · exact (base_bounds hz a).2
        exact (pole_bounds (hb i hi)).2) (hn i hi)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left total (by norm_num [s0,φ])
  have budget := rate_budget hz small he hpq a
  have np : 0 ≤ surplusRate z p a := le_max_left _ _
  have nq : 0 ≤ surplusRate z q a := le_max_left _ _
  have point (i) (hi : i ∈ S) :
      sideRate z (b i) a (f i ≠ U ∧ f i ≠ V)*v i ≤ baseRate z a*v i +
      (if f i = U then surplusRate z p a*v i else 0) +
      (if f i = V then surplusRate z q a*v i else 0) := by
    have d : 0 ≤ v i := hn i hi
    have cap (t) (ht : 1-b i ≤ t) : poleRate (b i)*v i ≤ baseRate z a*v i + surplusRate z t a*v i := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ d
      rw [baseRate,ite_eq_left small,poleRate,surplusRate]
      linarith only [le_max_right 0 (min 0.107 (1.85*t)-bRate z a),
        min_le_min (le_refl (0.107:ℝ)) (show 1.85*(1-b i) ≤ 1.85*t by linarith)]
    by_cases u : f i = U
    · rw [sideRate,ite_eq_right (fun h => h.1 u),ite_eq_left u]
      exact (cap p (hp i hi u)).trans (le_add_of_nonneg_right (ite_nonneg (mul_nonneg nq d) le_rfl))
    by_cases w : f i = V
    · rw [sideRate,ite_eq_right (fun h => h.2 w),ite_eq_right u,add_zero,ite_eq_left w]
      exact cap q (hq i hi w)
    rw [sideRate,ite_eq_left ⟨u,w⟩,ite_eq_right u,ite_eq_right w,add_zero,add_zero]
  have sum := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at sum
  exact sum.trans ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left total (base_bounds hz a).1) (one_extra S f U v hf np he hc))
    (one_extra S f V v hf nq he hc)).trans budget)

end Reservations.Exterior.Controls.Region
#print axioms Reservations.Exterior.Controls.Region.incoming_cost
