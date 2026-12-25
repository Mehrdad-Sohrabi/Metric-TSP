import Reservations.PriceIntervals
import Reservations.SpokeRows

/-! # Exact logarithmic average, reached-piece and charged-contact terms -/
noncomputable section
namespace Reservations.Spokes
open TSPGap Finset Classical PriceIntervals
set_option maxHeartbeats 1800000

def length := Real.log (0.07204:ℝ) - Real.log 0.046
def meanHeight := (0.07204-0.046)/length

theorem lower : 0.4485 ≤ length := by
  have a := Analysis.six_terms (by norm_num : (0:ℝ) ≤ 0.07204/0.046-1)
  rw [length,← Real.log_div (by norm_num) (by norm_num)]
  rw [add_sub_cancel] at a
  refine le_trans ?_ a
  norm_num

theorem pos : 0 < length := lt_of_lt_of_le (by norm_num) lower

theorem reached_constant : 2.70*1.10/0.734 ≤ length*18.55/2 := by
  linarith only [lower]

theorem vertex_constant :
    (1+(Column.u:ℝ))*2.70*(0.07204-0.046)/0.734*0.55 ≤ length*0.118 := by
  norm_num [Column.u]
  linarith only [lower]

abbrev Partition (events : Finset ℝ) := Split 0.046 0.07204 events

variable {events : Finset ℝ} (P : Partition events)

def penalty (s v : ℝ) (D : Cell → ℝ) (x : Cell) :=
  2.70*((1+(Column.u:ℝ))*s)*cutoff x/0.734*(1.10*D x + 0.55*v)

def budget (s v b : ℝ) := 18.55*((1+(Column.u:ℝ))*s)*b + 0.118*s*v

theorem cost_bound (s v b : ℝ) (D : Cell → ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hd : ∀ x ∈ P.cells, 0 ≤ D x)
    (cover : (∑ x ∈ P.cells, width x*D x)/2 ≤ b) :
    (∑ x ∈ P.cells, mass x * penalty s v D x) ≤ length*budget s v b := by
  let u := (1+(Column.u:ℝ))*s
  have hu : 0 ≤ u := mul_nonneg (by norm_num [Column.u]) hs
  have nn : 0 ≤ ∑ x ∈ P.cells, width x*D x :=
    sum_nonneg fun x hx => mul_nonneg (sub_nonneg.mpr (P.bounds x hx).2.1.le) (hd x hx)
  have hh := mul_le_mul_of_nonneg_right reached_constant (mul_nonneg hu nn)
  have vh := mul_le_mul_of_nonneg_right vertex_constant (mul_nonneg hs hv)
  have bb := mul_le_mul_of_nonneg_left cover
    (mul_nonneg (mul_nonneg pos.le (by norm_num : (0:ℝ) ≤ 18.55)) hu)
  have eq : (∑ x ∈ P.cells, mass x * penalty s v D x) =
      2.70*u*1.10/0.734*(∑ x ∈ P.cells, width x*D x) +
      2.70*u*0.55*v/0.734*(0.07204-0.046) := by
    have e : (∑ x ∈ P.cells, width x) = 0.07204-0.046 := P.total id
    rw [← e,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have he : mass x * cutoff x = width x :=
      mul_div_cancel₀ _ (P.positive (by norm_num) hx).ne'
    unfold penalty u
    rw [← he]
    ring
  rw [eq]
  unfold budget
  unfold u at *
  linear_combination hh + vh + bb

theorem mean_affine (a b : ℝ) :
    (∑ x ∈ P.cells, mass x * (a*cutoff x+b)) = length*(a*meanHeight+b) := by
  simp_rw [mul_add,mul_left_comm (mass _) a]
  rw [sum_add_distrib,← mul_sum,← sum_mul,P.mean (by norm_num),P.exact]
  change a*(0.07204-0.046) + length*b = _
  unfold meanHeight
  have hp := pos.ne'
  field_simp

end Reservations.Spokes
