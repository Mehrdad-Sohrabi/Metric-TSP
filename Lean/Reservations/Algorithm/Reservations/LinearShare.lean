import Reservations.GridList
import Reservations.Quotient

/-!
# A uniform scalar comparison for all exterior masses

The coefficient uses the integer-denominator estimate with k equal to
three. The child excess only enters the repair term. Near exterior mass
one we bound the chance of zero repairs separately, preventing the
guaranteed credit from vanishing prematurely.
-/
noncomputable section
namespace Reservations.Exterior.Single
open Incidence
set_option maxHeartbeats 1200000

def baseShare (b : ℝ) := 0.294 - 0.198*b

theorem share_linear {b u e : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (he : 0 ≤ e) (hu : u+b ≤ 2+e) :
    baseShare b - e/12 ≤ fraction b u - 1/2000000 := by
  have half : Real.exp ((1:ℝ)/2) ≤ 1/0.606 := by
    have hsq : Real.exp ((1:ℝ)/2)^2 = Real.exp 1 := by
      rw [sq,← Real.exp_add]; norm_num
    nlinarith only [hsq,Real.exp_one_lt_d9]
  have hminus : 0.606 ≤ Real.exp (-(1:ℝ)/2) := by
    rw [neg_div,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hpos : 1.5-b ≤ Real.exp (0.5-b) := by
    linarith only [Real.add_one_le_exp (0.5-b)]
  have h := mul_le_mul hminus hpos (by linarith) (Real.exp_pos _).le
  rw [← Real.exp_add,show -(1:ℝ)/2+(0.5-b) = -b by ring] at h
  have hex : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 := fraction_ge (b := b) (u := u) (k := 3) (by decide)
  norm_num [share] at h3
  have h4 := mul_le_mul_of_nonneg_left (show u ≤ 2+e-b by linarith)
    (show 0 ≤ (Real.exp (-b)+1)/2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left h (show 0 ≤ 6-(2-b)/2 by linarith)
  have h6 := mul_nonneg hb (sub_nonneg.mpr hb')
  unfold baseShare
  linarith only [h3,h4,h5,h6,hb,hb',mul_le_mul_of_nonneg_right hex he]

theorem fee_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0.0979 * tau paperPolicy.θ b ≤ 0.71 * baseShare b * b * (1-b) := by
  have h0 : tau paperPolicy.θ b ≤ b := min_le_left _ _
  have h1 : tau paperPolicy.θ b ≤ 0.578*(1-b) := by
    refine le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right ?_ (by linarith))
    norm_num [paperPolicy,odds,Column.theta]
  rcases le_total b 0.36 with h|h
  · have h' : 0.0979 ≤ 0.71*baseShare b*(1-b) := by
      unfold baseShare
      nlinarith only [h,sq_nonneg b]
    linarith only [h0,mul_le_mul_of_nonneg_right h' hb]
  · have h' : 0.0979*0.578 ≤ 0.71*baseShare b*b := by
      unfold baseShare
      linarith only [h,hb',mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb')]
    linarith only [h1,mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hb')]

theorem repair_floor {a b e d ρ : ℝ} (_hb : 0 ≤ b) (hb' : b ≤ 1)
    (he : 0 ≤ e) (hd : d ≤ 0.284) (hr : 0 ≤ ρ) (hr' : ρ ≤ 0.073)
    (h1 : 1-b-2*ρ*(1-b+(e+d)/2) ≤ a)
    (h2 : (1-b)*(b-(e+d)/2) ≤ a) :
    0.71*(1-b) - 0.073*e ≤ a := by
  rcases le_total (1-b) 0.145 with h|h
  · have h3 : 0.71-e/2 ≤ b-(e+d)/2 := by linarith
    linarith only [h2,mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hb'),
      mul_le_mul_of_nonneg_left h he,he]
  · have h3 : 1-b+(e+d)/2 ≤ 1-b+(e+0.284)/2 := by linarith
    have h4 := mul_le_mul_of_nonneg_right hr' (show 0 ≤ 1-b+(e+0.284)/2 by linarith)
    linarith only [h1,h,mul_le_mul_of_nonneg_left h3 hr,h4]

theorem child_linear {b u e m p t r : ℝ} (hm : 0 ≤ m) (hm' : m ≤ b)
    (hb : b ≤ 1) (he : 0 ≤ e) (hu : u+b ≤ 2+e)
    (hcap : u ≤ 4) (hp : 2 ≤ p) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (price : 2*t*(0.71*(1-b)-0.073*e) ≤ r) :
    (2*t) * (0.0979*tau paperPolicy.θ b - 0.21*(b-m) - 0.081*e*m) ≤
      m * ((fraction b u - 1/1000000/p)*r) := by
  have hb0 := hm.trans hm'
  have hb1 : 0 ≤ baseShare b := by unfold baseShare; linarith
  have hb2 : baseShare b ≤ 0.294 := by unfold baseShare; linarith
  have hsmall : 1/1000000/p ≤ 1/2000000 := by
    rw [div_le_iff₀ (by linarith : 0 < p)]; linarith
  have hg := share_linear hb0 hb he hu
  have hlow : baseShare b - e/12 ≤ fraction b u - 1/1000000/p := by linarith
  let f := max 0 (baseShare b - e/12)
  have hf : 0 ≤ f := le_max_left _ _
  have hf' : f ≤ baseShare b := max_le hb1 (by linarith)
  have loss : 0.71 * baseShare b * (1-b) ≤ 0.21 := by
    linarith only [hb2,mul_nonneg hb1 hb0]
  have hmid : 0.71*baseShare b*(1-b) - 0.081*e ≤ f*(0.71*(1-b)-0.073*e) := by
    have h1 := mul_le_mul_of_nonneg_right (show baseShare b-e/12 ≤ f from le_max_right _ _)
      (sub_nonneg.mpr hb)
    linarith only [h1,mul_le_mul_of_nonneg_right (hf'.trans hb2) he,mul_nonneg he hb0,he]
  have top := fee_bound hb0 hb
  have left : 0.0979*tau paperPolicy.θ b - 0.21*(b-m) - 0.081*e*m ≤
      m * (f * (0.71*(1-b)-0.073*e)) := by
    linarith only [top,mul_le_mul_of_nonneg_right loss (sub_nonneg.mpr hm'),
      mul_le_mul_of_nonneg_left hmid hm]
  by_cases hs : 0 ≤ fraction b u - 1/1000000/p
  · have hf2 : f ≤ fraction b u - 1/1000000/p := max_le hs hlow
    have h3 := mul_le_mul_of_nonneg_left price hf
    have h4 := mul_le_mul_of_nonneg_right hf2 hr
    linarith only [mul_le_mul_of_nonneg_left left (by positivity : 0 ≤ 2*t),
      mul_le_mul_of_nonneg_left (h3.trans h4) hm]
  · exfalso
    have hu4 : u ≤ 4 := hcap
    exact hs (by linarith only [fraction_floor hb hu4,hsmall])

end Reservations.Exterior.Single
