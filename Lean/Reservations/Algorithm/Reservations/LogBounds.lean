import Reservations.Analysis
import Reservations.Sites

/-! # Exact logarithm enclosures used at the spoke cutoffs and grid cap -/
noncomputable section
namespace Reservations.Analysis
set_option maxHeartbeats 1200000

theorem log_twelve {a : ℝ} (ha : 0 < a) :
    let z := a/(a+2)
    let lo := 2*(z+z^3/3+z^5/5+z^7/7+z^9/9+z^11/11)
    lo ≤ Real.log (1+a) ∧ Real.log (1+a) ≤ lo + 2*z^13/(13*(1-z^2)) := by
  intro z lo
  have hz : 0 < z := by unfold z; positivity
  have hz' : z < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h₂ : z^2 < 1 := by nlinarith
  let f (i : ℕ) := 2*(1/(2*(i:ℝ)+1))*z^(2*i+1)
  have full : HasSum f (Real.log (1+a)) := Real.hasSum_log_one_add ha.le
  have hf := (hasSum_nat_add_iff' 6).mpr full
  have eq : ∑ i ∈ Finset.range 6, f i = lo := by
    unfold f lo
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  rw [eq] at hf
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg z) h₂).mul_left (2*z^13/13)
  have major (i : ℕ) : f (i+6) ≤ (2*z^13/13)*(z^2)^i := by
    unfold f
    rw [show 2*(i+6)+1 = 2*i+13 by omega,pow_add,pow_mul]
    have hc : 1/(2*((i+6:ℕ):ℝ)+1) ≤ 1/13 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) i)])
    have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*(z^2)^i*z^13 by positivity)
    linarith
  have bound := hasSum_le major hf hg
  refine ⟨six_terms ha.le,?_⟩
  have hne : 1-z^2 ≠ 0 := by linarith
  have eq' : 2*z^13/13*(1-z^2)⁻¹ = 2*z^13/(13*(1-z^2)) := by field_simp
  rw [eq'] at bound
  linarith

theorem ratio_log {l r : ℝ} (hl : 0 < l) (hr : l < r) :
    let z := (r-l)/(r+l)
    let lo := 2*(z+z^3/3+z^5/5+z^7/7+z^9/9+z^11/11)
    lo ≤ Real.log (r/l) ∧ Real.log (r/l) ≤ lo + 2*z^13/(13*(1-z^2)) := by
  have rp := hl.trans hr
  have hp : 0 < r/l-1 := sub_pos.mpr ((one_lt_div hl).mpr hr)
  have h := log_twelve hp
  have e : (r/l-1)/(r/l-1+2) = (r-l)/(r+l) := by
    have : 0 < r/l-1+2 := by linarith
    field_simp
    ring
  simpa only [e,add_sub_cancel] using h

open Sites
theorem spoke_enclosure :
    (logLower logArg:ℝ) ≤ Real.log ((hMax:ℝ)/hMin) ∧
    Real.log ((hMax:ℝ)/hMin) ≤ (logUpper logArg:ℝ) := by
  have h : (0:ℝ) < hMin := by exact_mod_cast (by decide +kernel : 0 < hMin)
  have h' : (hMin:ℝ) < hMax := by exact_mod_cast spokePrices.1
  unfold logUpper logLower logArg
  push_cast
  exact ratio_log h h'

theorem spoke_mean :
    (hbarMin:ℝ) ≤ ((hMax:ℝ)-hMin)/Real.log ((hMax:ℝ)/hMin) ∧
    ((hMax:ℝ)-hMin)/Real.log ((hMax:ℝ)/hMin) ≤ (hbarMax:ℝ) := by
  have h : (0:ℝ) < logLower logArg := by exact_mod_cast (by decide +kernel : 0 < logLower logArg)
  have h' : (hMin:ℝ) < hMax := by exact_mod_cast spokePrices.1
  have he := spoke_enclosure
  unfold hbarMin hbarMax
  push_cast
  exact ⟨div_le_div_of_nonneg_left (sub_nonneg.mpr h'.le) (h.trans_le he.1) he.2,
    div_le_div_of_nonneg_left (sub_nonneg.mpr h'.le) h he.1⟩

end Reservations.Analysis
