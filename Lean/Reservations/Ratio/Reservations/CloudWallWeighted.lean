import Reservations.MixedActual

/-! Use a half-rate deduction on the two poles. The rest of the
conditional mean loss also improves the estimate of the pole links. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

private theorem half_charge {b : ℝ} (hb : 0.70 ≤ b) : ω .mixed b ≤ b/2 := by
  have t : τ b ≤ (1-b)*bStar := min_le_right _ _
  simp only [ω,ite_true]
  norm_num [splitWeight,bStar] at t ⊢
  linarith only [hb,t,min_le_right b (1-b)]

theorem weighted_mixed {ι : Type} (S : Finset ι) (off : ι → Prop)
    (m b cost Y : ι → ℝ) (C ξ d : ℝ)
    (hm : ∀ i ∈ S, 0 ≤ m i) (hb : ∀ i ∈ S, m i ≤ b i)
    (large : ∀ i ∈ S, ¬off i → 0.70 ≤ b i) (hc : ∀ i ∈ S, 0 ≤ cost i)
    (h : ∀ i ∈ S, ω .mixed (b i)+b i*0-cost i ≤ C*b i*Y i)
    (hξ : ∑ i ∈ S, (b i - m i) ≤ ξ)
    (hd : ∑ i ∈ S.filter off, (b i - m i) ≤ d) :
    (∑ i ∈ S, ω .mixed (b i)) - (ξ+d)/2 - (∑ i ∈ S, cost i) ≤
      C * ∑ i ∈ S, m i * Y i := by
  have item (i) (hi : i ∈ S) :
      ω .mixed (b i) - (b i - m i)/2 - (if off i then b i - m i else 0)/2 - cost i ≤
        C * (m i * Y i) := by
    have hz := h i hi
    rw [mul_zero,add_zero] at hz
    by_cases on : off i
    · have g := weight_child (hm i hi) (hb i hi)
        (show ω .mixed (b i) ≤ b i from Stage.price_le .combined _) (hc i hi) (h i hi)
      rw [ite_eq_left on]
      linarith only [g]
    have p := half_charge (large i hi on)
    have q := weight_child (a:=ω .mixed (b i) + b i/2) (g:=-1/2) (C:=C) (Y:=Y i)
      (hm i hi) (hb i hi) (by linarith only [p]) (hc i hi) (by linarith only [hz])
    rw [ite_eq_right on]
    linarith only [q]
  have total := sum_le_sum item
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← sum_div,← sum_div,← sum_filter,
    ← mul_sum] at total
  linarith only [hξ,hd,total]

theorem weighted_substitute {e ξ A T R d : ℝ} (he : 0 ≤ e) (he' : e ≤ 2)
    (hξ : ξ ≤ e/2) (ha : A ≤ 1) (ht : 0 ≤ T) (hd : 0 ≤ d)
    (hq : (1-e/2)*(A-(ξ+d)/2-T)/(2+e-ξ) ≤ R) (r : ℝ) (hr : 0 ≤ r) :
    Score.scale r e*(A-e/2-T+(e/2-d)/2) ≤ r*R := by
  have h : (A-e/2-T+(e/2-d)/2)/(2+e-e/2) ≤ (A-(ξ+d)/2-T)/(2+e-ξ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [mul_nonneg (sub_nonneg.mpr hξ) (show 0 ≤ (2+e+d)/2-A+T by linarith)]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-e/2 by linarith)
  rw [← mul_div_assoc,← mul_div_assoc] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh.trans hq) hr)
  unfold Score.scale
  exact le_of_eq (by rw [show 2+e-e/2 = (4+e)/2 by ring, div_div_eq_mul_div]; ring)

end Reservations.Exterior.Controls.Region
#print axioms Reservations.Exterior.Controls.Region.weighted_mixed
#print axioms Reservations.Exterior.Controls.Region.weighted_substitute
