import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative estimates for the near-integral case

All decimal literals in this file denote exact rational numbers in ℝ. The charge
bounds are in units of βp unless the displayed hypotheses specify a different
scale. The hypotheses on aggregate charges distinguish the cost calculations
proved here from the graph-theoretic construction of the charges.
-/
namespace RecursiveTSP.Charges
open Finset
noncomputable section

/-- One-sided remainder after taking the heavier side with probability s = 1/2 + w. -/
def m₁ (w : ℝ) := 1.00175 - 0.9885 * (1 / 2 + w)

/-- Remainder on the lighter side. -/
def m₂ (w : ℝ) := 1.00175 - 0.9885 * (1 / 2 - w)

/-- Upper bound on odd parity on the heavy side, including the failure cost. -/
def A (w : ℝ) := 1 / 2 + 0.0115 * (1 / 2 + w) + w * (2 * 1.23 * m₁ w + 0.023 - 1)

/-- Upper bound on odd parity on the light side, including the failure cost. -/
def B (w : ℝ) := 1 / 2 + 0.0115 * (1 / 2 + w) + w * Real.exp (-(2 * (0.297 + w)))

/-- Correction for charging the same marked bundle once. -/
def E (w : ℝ) := max (0.018 - 0.11*w) 0 - 0.0115 * 0.9885 * (1 / 2 + w)^2 -
    2*w*0.9885*(1 / 2 + w)*(0.023 / 2 - 0.00025)

private theorem exp_center : (2.7015 : ℝ) ≤ Real.exp 0.994 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.994) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Fourth-power lower bound for the exponential, valid for x ≥ -4. -/
private theorem exp_fourth {x : ℝ} (hx : -4 ≤ x) : (x / 4 + 1)^4 ≤ Real.exp x := by
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ x / 4 + 1) (Real.add_one_le_exp (x / 4)) 4
  rw [← Real.exp_nat_mul, show (↑(4 : ℕ) : ℝ) * (x / 4) = x by push_cast; ring] at hp
  exact hp

/-- Polynomial certificate after translating to x = 2(w - 0.2). -/
private theorem exp_poly {x : ℝ} (hx : -1 ≤ x) (hy : x ≤ 1) :
    0.7052 + 0.49425*x ≤ (0.2611 - 0.078*x) * (2.7015 * (x/4+1)^4) := by
  have h2 : x^2 ≤ 1 := by nlinarith
  have h3 : x^3 ≤ x^2 := by linarith [mul_le_mul_of_nonneg_right hy (sq_nonneg x)]
  have h4 : x^4 ≤ x^2 := by linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
  have h5 : x^5 ≤ x^2 := by linarith [mul_le_mul_of_nonneg_right hy (sq_nonneg (x^2))]
  linarith only [h3, h4, h5, sq_nonneg x, sq_nonneg (x + 0.03)]

/-- Bound for the unique exponential term in the two-terminal calculation.
The argument uses a polynomial lower bound for exp centered at s = 0.7. -/
theorem exponential_term {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    m₂ w * Real.exp (-(2 * (0.297 + w))) ≤ 0.2923 - 0.156*w := by
  let x := 2*(w-0.2)
  have hx : -1 ≤ x := by unfold x; linarith
  have hy : x ≤ 1 := by unfold x; linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [show 2*(0.297+w) = 0.994 + x by unfold x; ring, Real.exp_add]
  have h := exp_poly hx hy
  rw [show 0.2611 - 0.078*x = 0.2923 - 0.156*w by unfold x; ring,
      show 0.7052 + 0.49425*x = m₂ w by unfold m₂ x; ring] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul exp_center (exp_fourth (by linarith : -4 ≤ x)) (by positivity)
      (Real.exp_pos _).le) (by linarith))

/-- Charge bound in the single-bundle case of (28). -/
theorem one_bundle_le {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    0.00175 + E w + 1.00175*A w + m₂ w * B w < 0.870 := by
  have h := mul_le_mul_of_nonneg_left (exponential_term hw hw') hw
  unfold A B E m₁ m₂ at *
  rcases max_choice (0.018 - 0.11*w) 0 with hmax | hmax <;> rw [hmax]
  · linarith only [h, sq_nonneg (w - 0.182), hw, sq_nonneg w]
  · linarith only [h, sq_nonneg (w - 0.203), hw, sq_nonneg w]

/-- Charge per bundle when the separating node has two marked bundles. -/
theorem per_bundle_le {w : ℝ} (hw : 0 ≤ w) :
    (1/2+w+0.006)*A w + E w < 0.40 := by
  have h3 : 0 ≤ w^3 := by positivity
  unfold A m₁ E
  rcases max_choice (0.018 - 0.11*w) 0 with hmax | hmax <;> rw [hmax]
  · linarith only [h3, sq_nonneg (w - 0.27), hw, sq_nonneg w]
  · linarith only [h3, sq_nonneg (w - 0.32), hw, sq_nonneg w]


/-- The price of a tie plus a possible extra payment when the larger extremal
shore strictly contains the child. -/
theorem correction_le {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    max (0.01175-1.9885*w) 0 +
    max (0.011625*(0.506-w) - 2*w*0.23*0.9885*(0.5+w)*m₁ w) 0 ≤
    max (0.018-0.11*w) 0 := by
  have hm : 0.506 - w ≤ m₁ w := by unfold m₁; linarith
  have hp : 0 ≤ m₁ w := by linarith
  have hsave : 0.22*w*(0.506-w) ≤ 2*w*0.23*0.9885*(0.5+w)*m₁ w := by
    calc
      _ ≤ 0.22*w*m₁ w := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hp
        linarith [sq_nonneg w]
  have he : 0.011625*(0.506-w) - 2*w*0.23*0.9885*(0.5+w)*m₁ w ≤
      max (0.006 - 0.11*w) 0 := by
    by_cases h : w ≤ 0.053
    · refine le_trans ?_ (le_max_left _ _)
      linarith [mul_le_mul_of_nonneg_right h hw]
    · refine le_trans ?_ (le_max_right _ _)
      linarith [mul_nonneg (by linarith : 0 ≤ 0.22*w - 0.011625) (by linarith : 0 ≤ 0.506-w)]
  refine le_trans (add_le_add_right (max_le he (le_max_right _ _)) _) ?_
  have hL := le_max_left (0.018-0.11*w) (0 : ℝ)
  have hR := le_max_right (0.018-0.11*w) (0 : ℝ)
  rcases max_choice (0.01175-1.9885*w) 0 with ht | ht <;> rw [ht] <;>
    rcases max_choice (0.006-0.11*w) 0 with hu | hu <;> rw [hu] <;> linarith only [hL, hR, hw]

/-- Exceptional case where the lighter shore is not inside the chosen child. -/
theorem exceptional_le {w : ℝ} (_hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (h : 0.9885 * (1 / 2 - w) ≤ 0.003 + 0.00025) :
    (1/2+w+0.006)*A w + m₁ w + 0.63*1.00175 + 0.003 + 0.00025 < 0.71 := by
  have hA : A w ≤ 0.05 := by
    unfold A m₁
    linarith [sq_nonneg (w - 0.496)]
  have hm : m₁ w ≤ 0.018 := by unfold m₁; linarith
  linarith [mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ 1/2+w+0.006)]

/-- The five alternatives for two complementary terminal orientations. The
first two apply to a fully separated bundle and a mostly unmarked boundary.
The remaining three use the choice of a side of the separating bundle. -/
def TerminalCases (z : ℝ) : Prop :=
  (∃ q r : ℝ, q ≤ 1.00175 ∧ r ≤ 1.00175 ∧
    z ≤ (q - (1-0.017/2)) + 0.63*r + 0.00325) ∨
  (∃ q r : ℝ, q+r ≤ 2*1.00175 - 0.99 ∧ z ≤ 0.63*(q+r) + 2*0.00325) ∨
  (∃ w : ℝ, 0 ≤ w ∧ w ≤ 1/2 ∧ 0.9885*(1/2-w) ≤ 0.003+0.00025 ∧
    z ≤ (1/2+w+0.006)*A w + m₁ w + 0.63*1.00175 + 0.003 + 0.00025) ∨
  (∃ w v : ℝ, 0 ≤ w ∧ 0 ≤ v ∧
    z ≤ ((1/2+w+0.006)*A w + E w) + ((1/2+v+0.006)*A v + E v) +
      (2*1.00175 - 2*(1-0.017/2))) ∨
  (∃ w : ℝ, 0 ≤ w ∧ w ≤ 1/2 ∧ z ≤ 0.00175 + E w + 1.00175*A w + m₂ w * B w)

/-- The estimate (28) for charges satisfying the terminal case bounds. -/
theorem two_terminal_cost_le {z : ℝ} (h : TerminalCases z) : z ≤ 0.870 := by
  rcases h with ⟨q,r,hq,hr,hz⟩ | ⟨q,r,hqr,hz⟩ | ⟨w,hw,hw',he,hz⟩ |
    ⟨w,v,hw,hv,hz⟩ | ⟨w,hw,hw',hz⟩
  · linarith
  · linarith
  · linarith [exceptional_le hw hw' he]
  · linarith [per_bundle_le hw, per_bundle_le hv]
  · exact le_trans hz (one_bundle_le hw hw').le

/-- Separate budgets for failed tests, residual mass, missing the marked part,
and the three cases for the farthest partner. The variables for retained cuts
refer to payments before dividing by the retention probability. -/
def NonterminalTests (L L₀ β N : ℝ) : Prop :=
  ∃ failed residual zero farF farG neither : ℝ,
    0.968 * (N - failed) ≤ residual + zero + farF + farG + neither ∧
    failed ≤ 0.115 * (0.017+0.003+0.00025) / 2 * β * L ∧
    residual ≤ (0.017 + 1.5*0.00025) *
      ((0.017 + 3*0.00025)+(0.017+0.003)/2) * β * L ∧
    zero ≤ 1.003 * 0.00025 * β * L ∧
    farF ≤ 1.003 * 0.115 * β *
      ((0.003 + 3*0.00025)*L + (0.017-0.003)*L₀) ∧
    farG ≤ 1.003 * 0.115 * (0.003+3*0.00025) * β * L ∧
    neither ≤ 1.003 * 4*0.00025 * β * L

/-- The estimate (26) after summing the individual tests. -/
theorem nonterminal_cost_le {L L₀ β N : ℝ} (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (h₀ : L₀ ≤ 0.071956 * L) (h : NonterminalTests L L₀ β N) :
    N ≤ 0.003972 * β * L := by
  obtain ⟨failed,residual,zero,farF,farG,neither,hsum,hfail,hres,hzero,hF,hG,hneither⟩ := h
  linarith only [hsum,hfail,hres,hzero,hF,hG,hneither,mul_nonneg hβ hL,
    mul_le_mul_of_nonneg_left h₀ hβ]

section Bernoulli
variable {ι : Type*} [DecidableEq ι]

/-- The probability of an odd number of successes for independent Bernoullis. -/
def oddProbability (I : Finset ι) (q : ι → ℝ) : ℝ :=
  ∑ S ∈ I.powerset, if Odd S.card then (∏ i ∈ S, q i) * ∏ i ∈ I \ S, (1 - q i) else 0

/-- Evaluation of the parity generating function at -1. -/
theorem oddProbability_eq (I : Finset ι) (q : ι → ℝ) :
    1 - 2 * oddProbability I q = ∏ i ∈ I, (1 - 2*q i) := by
  have hmass : (∑ S ∈ I.powerset, (∏ i ∈ S, q i) * ∏ i ∈ I \ S, (1 - q i)) = 1 := by
    rw [← prod_add q (fun i => 1 - q i)]
    simp
  have hneg : (∏ i ∈ I, (1 - 2*q i)) = ∏ i ∈ I, (-q i + (1 - q i)) := by
    refine prod_congr rfl ?_
    intro i _
    ring
  unfold oddProbability
  conv_lhs => lhs; rw [← hmass]
  rw [hneg, prod_add (fun i => -q i) (fun i => 1 - q i), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro S _
  rw [prod_neg]
  by_cases h : Odd S.card
  · rw [ite_eq_left h, h.neg_one_pow]
    ring
  · rw [ite_eq_right h, (Nat.not_odd_iff_even.mp h).neg_one_pow]
    ring

omit [DecidableEq ι] in
/-- Each Bernoulli parameter is rounded to the nearer endpoint of [0,1].
Only an odd number of roundings to one can yield a negative parity product. -/
theorem parity_sign (I : Finset ι) (q : ι → ℝ) :
    (∏ i ∈ I, (1 - 2*q i)) =
      (-1 : ℝ)^(I.filter (fun i => 1/2 < q i)).card * ∏ i ∈ I, |1 - 2*q i| := by
  rw [← prod_const, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  by_cases h : 1/2 < q i
  · rw [ite_eq_left h, abs_of_nonpos (by linarith : 1 - 2*q i ≤ 0)]
    ring
  · rw [ite_eq_right h, abs_of_nonneg (by linarith : 0 ≤ 1 - 2*q i), one_mul]

private theorem abs_factor_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    |1 - 2*q| ≤ Real.exp (-2 * |q - (if 1/2 < q then 1 else 0)|) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  by_cases h : 1/2 < q
  · rw [ite_eq_left h, abs_of_nonpos (by linarith : 1 - 2*q ≤ 0),
      abs_of_nonpos (by linarith : q - 1 ≤ 0)]
    linarith
  · rw [ite_eq_right h, abs_of_nonneg (by linarith : 0 ≤ 1 - 2*q), sub_zero, abs_of_nonneg h0]
    linarith

omit [DecidableEq ι] in
/-- The decay estimate in terms of the distance to the rounded count. -/
theorem parity_magnitude {I : Finset ι} {q : ι → ℝ}
    (hq : ∀ i ∈ I, 0 ≤ q i ∧ q i ≤ 1) :
    |∏ i ∈ I, (1 - 2*q i)| ≤
      Real.exp (-2 * |(∑ i ∈ I, q i) - ((I.filter (fun i => 1/2 < q i)).card : ℝ)|) := by
  let r (i : ι) : ℝ := q i - (if 1/2 < q i then 1 else 0)
  have hr : ∑ i ∈ I, r i = (∑ i ∈ I, q i) - ((I.filter (fun i => 1/2 < q i)).card : ℝ) := by
    unfold r
    rw [sum_sub_distrib, sum_boole]
  rw [abs_prod, ← hr]
  calc
    _ ≤ ∏ i ∈ I, Real.exp (-2 * |r i|) := by
      refine prod_le_prod₀ (fun i _ => abs_nonneg _) ?_
      exact fun i hi => abs_factor_le (hq i hi).1 (hq i hi).2
    _ = Real.exp (-2 * ∑ i ∈ I, |r i|) := by rw [← Real.exp_sum, mul_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [abs_sum_le_sum_abs r I])

/-- The odd probability is controlled by distance from the mean to odd
integers. This estimate covers both the ordinary and the lighter-side test. -/
theorem oddProbability_le {I : Finset ι} {q : ι → ℝ}
    (hq : ∀ i ∈ I, 0 ≤ q i ∧ q i ≤ 1) {d : ℝ}
    (hd : ∀ k : ℕ, Odd k → d ≤ |(∑ i ∈ I, q i) - (k : ℝ)|) :
    oddProbability I q ≤ (1 + Real.exp (-2 * d)) / 2 := by
  have hpar := oddProbability_eq I q
  rcases Nat.even_or_odd (I.filter (fun i => 1/2 < q i)).card with he | ho
  · rw [parity_sign, he.neg_one_pow, one_mul] at hpar
    have hprod : 0 ≤ ∏ i ∈ I, |1 - 2*q i| := prod_nonneg (fun _ _ => abs_nonneg _)
    linarith [Real.exp_pos (-2 * d)]
  · have hm := (parity_magnitude hq).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hd _ ho) (by norm_num : (-2 : ℝ) ≤ 0)))
    linarith [neg_le_of_abs_le hm]

/-- The mean in [1+s-0.203, 1+s+0.203] stays far from odd integers. -/
theorem oddProbability_near {I : Finset ι} {q : ι → ℝ}
    (hq : ∀ i ∈ I, 0 ≤ q i ∧ q i ≤ 1) {s : ℝ} (hs : s ≤ 1)
    (hμ : |(∑ i ∈ I, q i) - (1+s)| ≤ 0.203) :
    oddProbability I q ≤ (1 + Real.exp (-2 * (s - 0.203))) / 2 := by
  apply oddProbability_le hq
  intro k hk
  obtain ⟨hl, hu⟩ := abs_le.mp hμ
  by_cases h : k = 1
  · subst k
    exact le_abs.mpr (.inl (by norm_num; linarith))
  · have hk' : (3 : ℝ) ≤ k := by
      rw [Nat.odd_iff] at hk
      exact_mod_cast (show 3 ≤ k by omega)
    exact le_abs.mpr (.inr (by linarith))

/-- One-terminal nonexceptional odd probability bound from Appendix B.5. -/
theorem one_side_probability {I : Finset ι} {q : ι → ℝ}
    (hq : ∀ i ∈ I, 0 ≤ q i ∧ q i ≤ 1)
    (hμ : |(∑ i ∈ I, q i) - 2| ≤ 0.203) : oddProbability I q ≤ 0.63 := by
  have hm := oddProbability_near hq (le_refl 1) (by norm_num at hμ ⊢; exact hμ)
  have h4 : (4 : ℝ) ≤ Real.exp (2 * (1 - 0.203)) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2 * (1 - 0.203)) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsmall := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h4
  rw [neg_mul, Real.exp_neg, ← one_div] at hm
  linarith

end Bernoulli

section Coins
variable {Ω : Type*} (F : Finset Ω) (μ : Ω → ℝ) (Y : Ω → ℕ)

/-- Counting a zero costs two units when bounding evenness from the mean. -/
theorem even_mass_from_mean (hμ : ∀ i ∈ F, 0 ≤ μ i) (ht : ∑ i ∈ F, μ i = 1) :
    (∑ i ∈ F, if Even (Y i) then μ i else 0) ≤
      (∑ i ∈ F, μ i * (Y i : ℝ)) - 1 + 2 * (∑ i ∈ F, if Y i = 0 then μ i else 0) := by
  rw [← ht, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases hz : Y i = 0
  · simp [hz]; linarith
  rw [ite_eq_right hz]
  by_cases he : Even (Y i)
  · rw [ite_eq_left he]
    have hg : (2 : ℝ) ≤ Y i := by
      exact_mod_cast (show 2 ≤ Y i by obtain ⟨k,hk⟩ := he; omega)
    linarith [mul_le_mul_of_nonneg_left hg (hμ i hi)]
  · rw [ite_eq_right he]
    have hg : (1 : ℝ) ≤ Y i := by exact_mod_cast (show 1 ≤ Y i by omega)
    linarith [mul_le_mul_of_nonneg_left hg (hμ i hi)]

/-- Counting two or more costs one fewer unit for a positive count. This
gives the tail test used in the nonterminal estimate. -/
theorem double_mass_from_mean (hμ : ∀ i ∈ F, 0 ≤ μ i) :
    (∑ i ∈ F, if 2 ≤ Y i then μ i else 0) ≤
      (∑ i ∈ F, μ i * (Y i : ℝ)) - (∑ i ∈ F, μ i) +
      (∑ i ∈ F, if Y i = 0 then μ i else 0) := by
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases hz : Y i = 0
  · simp [hz]
  rw [ite_eq_right hz]
  by_cases he : 2 ≤ Y i
  · rw [ite_eq_left he]
    have hg : (2 : ℝ) ≤ Y i := by exact_mod_cast he
    linarith [mul_le_mul_of_nonneg_left hg (hμ i hi)]
  · rw [ite_eq_right he]
    have hg : (1 : ℝ) ≤ Y i := by exact_mod_cast (show 1 ≤ Y i by omega)
    linarith [mul_le_mul_of_nonneg_left hg (hμ i hi)]

/-- Tail estimate (25) for a conditional law. Here p is the probability of
acceptance, q the conditional probability of connectivity, and F carries the
conditional law given both events. -/
theorem internal_tail (hμ : ∀ i ∈ F, 0 ≤ μ i) (ht : ∑ i ∈ F, μ i = 1)
    (hpos : ∀ i ∈ F, Y i ≠ 0) {p q b e : ℝ} (hp : 0 ≤ p) (_hq : 0 ≤ q) (hq' : q ≤ 1)
    (hmean : (∑ i ∈ F, μ i * (Y i : ℝ)) ≤ b + e/2) :
    p*q*(∑ i ∈ F, if 2 ≤ Y i then μ i else 0) ≤ p*(b-1+e/2) := by
  have hz : (∑ i ∈ F, if Y i = 0 then μ i else 0) = 0 :=
    sum_eq_zero (fun i hi => ite_eq_right (hpos i hi))
  have hm := double_mass_from_mean F μ Y hμ
  have hn : 0 ≤ ∑ i ∈ F, if 2 ≤ Y i then μ i else 0 :=
    sum_nonneg fun i hi => by split; exact hμ i hi; exact le_rfl
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  exact (mul_le_of_le_one_left hn hq').trans (by linarith)

/-- On success the side indicator is a fresh coin of mean a. Failure can
change the parity for at most s of its mass, where a, 1-a ≤ s. The variable
y is the mass on which the residual count is even, and fe, fo split failure
mass by the same event. -/
theorem coin_comparison {a s y z fe fo : ℝ} (ha : a ≤ s) (ha' : 1-a ≤ s)
    (hfe : 0 ≤ fe) (hfo : 0 ≤ fo) (hf : fe+fo ≤ 0.0115)
    (h : z ≤ a*(y-fe) + (1-a)*(1-y-fo) + fe+fo) :
    z ≤ a*y + (1-a)*(1-y) + 0.0115*s := by
  have hs : 0 ≤ s := by linarith
  linarith only [h, mul_le_mul_of_nonneg_right ha hfo,
    mul_le_mul_of_nonneg_right ha' hfe, mul_le_mul_of_nonneg_right hf hs]

/-- Heavy-side bound from the conditional mean, the probability of missing
the common interface, and the coin law on success. -/
theorem heavy_side (hμ : ∀ i ∈ F, 0 ≤ μ i) (ht : ∑ i ∈ F, μ i = 1)
    {w z fe fo : ℝ} (hw : 0 ≤ w) (hfe : 0 ≤ fe) (hfo : 0 ≤ fo)
    (hf : fe+fo ≤ 0.0115)
    (hmean : (∑ i ∈ F, μ i * (Y i : ℝ)) ≤ 1 - 0.003/2 + 1.23*m₁ w + 0.020/2)
    (hzero : (∑ i ∈ F, if Y i = 0 then μ i else 0) ≤ 0.003/2)
    (hcoin : let y := ∑ i ∈ F, if Even (Y i) then μ i else 0
             z ≤ (1/2+w)*(y-fe) + (1-(1/2+w))*(1-y-fo) + fe+fo) :
    z ≤ A w := by
  have hc := coin_comparison (a := 1/2+w) (s := 1/2+w) le_rfl (by linarith) hfe hfo hf
    (y := ∑ i ∈ F, if Even (Y i) then μ i else 0) hcoin
  have he : (∑ i ∈ F, if Even (Y i) then μ i else 0) ≤ 1.23*m₁ w + 0.023/2 :=
    (even_mass_from_mean F μ Y hμ ht).trans (by linarith)
  unfold A
  linarith only [hc, mul_le_mul_of_nonneg_left he hw]

/-- Light-side bound from the Bernoulli law and the coin law on success. -/
theorem light_side {ι : Type*} [DecidableEq ι] {I : Finset ι} {q : ι → ℝ}
    (hq : ∀ i ∈ I, 0 ≤ q i ∧ q i ≤ 1)
    {w z fe fo : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) (hfe : 0 ≤ fe) (hfo : 0 ≤ fo)
    (hf : fe+fo ≤ 0.0115)
    (hmean : |(∑ i ∈ I, q i) - (1+(1/2+w))| ≤ 0.203)
    (hcoin : let y := 1-oddProbability I q
             z ≤ (1/2-w)*(y-fe) + (1-(1/2-w))*(1-y-fo) + fe+fo) :
    z ≤ B w := by
  have hc := coin_comparison (a := 1/2-w) (s := 1/2+w) (by linarith) (by linarith)
    hfe hfo hf (y := 1-oddProbability I q) hcoin
  have ho := oddProbability_near hq (by linarith : 1/2+w ≤ 1) hmean
  rw [show -2 * (1/2+w-0.203) = -(2*(0.297+w)) by ring] at ho
  unfold B
  linarith only [hc, mul_le_mul_of_nonneg_left ho hw]

end Coins

end
end RecursiveTSP.Charges
