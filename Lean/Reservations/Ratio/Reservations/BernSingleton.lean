import Reservations.Exterior
import TSPGap.BernoulliCount
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The singleton lower bound for sums of independent Bernoulli variables

This is Lemma 5.2 (`ext:bern`). The reduction to a shifted binomial distribution
uses the extremal theorem in TSPGap.Hoeffding. Both the exponential estimate
and the global affine estimate use the numerical constants of the draft.
-/

noncomputable section
namespace Reservations.Exterior.Trials
open Finset TSPGap TSPGap.Bernoulli Real
set_option maxHeartbeats 900000

/-- A logarithmic estimate with the quadratic remainder retained. -/
theorem log_estimate {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    -(q*(2-q)) / (2*(1-q)) ≤ log (1-q) := by
  let f := fun t : ℝ => log (1-t) + (t*(2-t))/(2*(1-t))
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 q) :
      HasDerivAt f (t^2 / (2*(1-t)^2)) t := by
    have h : 0 < 1-t := sub_pos.mpr (lt_of_le_of_lt ht.2 hq1)
    have a := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)
    have b := (hasDerivAt_const t (2:ℝ)).sub (hasDerivAt_id' t)
    have c := (hasDerivAt_const t (2:ℝ)).mul a
    have d := (a.log h.ne').add (((hasDerivAt_id' t).mul b).div c (by simp only [Pi.mul_apply,Pi.sub_apply]; positivity))
    convert d using 1
    simp only [Pi.mul_apply,Pi.sub_apply]
    field_simp
    ring
  have hm : MonotoneOn f (Set.Icc 0 q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) q)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      positivity
  have h := hm (Set.left_mem_Icc.mpr hq) (Set.right_mem_Icc.mpr hq) hq
  simp only [f,sub_zero,log_one,zero_mul,zero_div,zero_add] at h
  rw [neg_div]
  linarith only [h]

theorem equal_ratio (k : ℕ) (hk : 1 ≤ k) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ((k:ℝ)+1)*q ≤ 2) :
    exp (-((k:ℝ)*q)) ≤ (1-q)^(k-1) := by
  rw [← Real.le_log_iff_exp_le (by positivity),Real.log_pow,
    Nat.cast_sub hk,Nat.cast_one]
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_estimate hq hq1) (sub_nonneg.mpr hk'))
  have hp : 0 < 1-q := sub_pos.mpr hq1
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg hq (sub_nonneg.mpr h)]

theorem exp_two_thirds : (0.513:ℝ) ≤ exp (-(2/3:ℝ)) := by
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
  have h3 : ((0.513:ℝ)*exp (2/3))^3 ≤ 1 := by
    rw [mul_pow,← Real.exp_nat_mul]
    norm_num
    rw [show (2:ℝ) = 1 + 1 by norm_num,Real.exp_add]
    nlinarith only [mul_self_le_mul_self (Real.exp_pos _).le Real.exp_one_lt_d9.le]
  by_contra! h
  exact h3.not_gt (one_lt_pow₀ h (by decide))

theorem tangent {m : ℝ} (hm : m ≤ 5/3) : 0.513 * (5/3-m) ≤ exp (-m) := by
  calc
    _ ≤ exp (-(2/3:ℝ)) * (5/3-m) := mul_le_mul_of_nonneg_right exp_two_thirds (sub_nonneg.mpr hm)
    _ ≤ exp (-(2/3:ℝ)) * exp (2/3-m) :=
      mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (2/3-m)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem exp_four_thirds {m : ℝ} (hm : 4/3 ≤ m) : exp (-m) ≤ 0.30 := by
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  have h0 : (1+4/21:ℝ)^7 ≤ exp m := by
    refine le_trans (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (4/21)]) 7
      (b := Real.exp (4/21))) ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [hm]
  linarith only [h0]

theorem binomial_exp (k : ℕ) (hk : 1 ≤ k) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hm : (k:ℝ)*q ≤ 1.4) :
    exp (-((k:ℝ)*q)) ≤ (1-q)^(k-1) := by
  by_cases h : ((k:ℝ)+1)*q ≤ 2
  · exact equal_ratio k hk hq hq1 h
  have he : k = 2 := by
    by_cases h2 : k ≤ 1
    · have h1 : k = 1 := by omega
      subst k
      norm_num at h
      linarith
    by_contra hne
    have h3 : (3:ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
    nlinarith only [h,hm,mul_le_mul_of_nonneg_right h3 hq]
  subst k
  norm_num at h hm ⊢
  exact (exp_four_thirds (by linarith)).trans (by linarith)

theorem certain_exp {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ 1.4) :
    m * exp (-m) ≤ 2 - m := by
  rcases le_total m 1 with h|h
  · have he : exp (-m) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith only [h,mul_le_mul_of_nonneg_left he h0]
  have he : exp (-m) ≤ 0.4 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.exp_one_gt_d9,Real.exp_le_exp.mpr h]
  linarith only [hm,mul_le_mul_of_nonneg_left he h0]

theorem binomial_linear (k : ℕ) (hk : 1 ≤ k) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hm : (k:ℝ)*q ≤ 5/3) :
    0.513 * (5/3-(k:ℝ)*q) ≤ (1-q)^(k-1) := by
  rcases le_total ((k:ℝ)*q) 1.4 with h|h
  · exact (tangent hm).trans (binomial_exp k hk hq hq1 h)
  by_cases ht : ((k:ℝ)+1)*q ≤ 2
  · exact (tangent hm).trans (equal_ratio k hk hq hq1 ht)
  have hk4 : k ≤ 4 := by
    by_contra hn
    have h5 : (5:ℝ) ≤ k := by exact_mod_cast (by omega : 5 ≤ k)
    nlinarith only [ht,hm,mul_le_mul_of_nonneg_right h5 hq]
  refine le_trans (b := 1/6) (by linarith only [h]) ?_
  have hi : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num at hm ⊢
    linarith
  · norm_num at hm ⊢
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/9) (by linarith : 4/9 ≤ 1-q) 2]
  · norm_num at hm ⊢
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/12) (by linarith : 7/12 ≤ 1-q) 3]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem prob_nonneg {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    0 ≤ probCount q k := by
  apply sum_nonneg
  intro t _
  exact mul_nonneg (prod_nonneg fun i _ => (hq i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (hq i).2)

/-- Any linear functional of the count probabilities is minimized by a
    shifted binomial. Here the objective is the mass at one. -/
theorem singleton_min (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {m : ℝ} (hm : (∑ i, p i) = m) (hu : m ≤ 5/3) (L : ℝ)
    (hc : m * L ≤ 2-m)
    (hb : ∀ (k : ℕ) (a : ℝ), 1 ≤ k → 0 < a → a < 1 →
      (k:ℝ)*a = m → L ≤ (1-a)^(k-1)) :
    m * L ≤ probCount p 1 := by
  have h0 : 0 ≤ m := hm ▸ sum_nonneg (fun i _ => (hp i).1)
  have h1 : m ≤ (Fintype.card ι : ℝ) := by
    simpa [hm] using sum_le_sum (s := (univ : Finset ι)) (fun i _ => (hp i).2)
  obtain ⟨q,hq,hqm,⟨a,ha,ha',ht⟩,hmin⟩ := exists_min_three_valued (ι := ι)
    (fun n => if n = 1 then (1:ℝ) else 0) m h0 h1
  have hle := hmin p hp hm
  rw [expect_indicator,expect_indicator] at hle
  apply le_trans _ hle
  let O := univ.filter fun i => q i = 1
  let Z := univ.filter fun i => q i = 0
  have hO : ∀ i ∈ O, q i = 1 := fun _ h => (mem_filter.mp h).2
  have hZ : ∀ i ∈ Z, q i = 0 := fun _ h => (mem_filter.mp h).2
  have hv : ∀ i, i ∉ O → i ∉ Z → q i = a := by
    intro i ho hz
    have h1' : q i ≠ 1 := fun h => ho (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h0' : q i ≠ 0 := fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact ((ht i).resolve_left h0').resolve_right h1'
  have hd : Disjoint O Z := disjoint_left.mpr fun i hi hj =>
    one_ne_zero ((hO i hi).symm.trans (hZ i hj))
  let k := (univ \ (O ∪ Z)).card
  have he : (O.card : ℝ) + (k:ℝ)*a = m :=
    (sum_threeValued q O Z a hO hZ hv hd).symm.trans hqm
  have hO1 : O.card ≤ 1 := by
    by_contra hh
    have h2 : (2:ℝ) ≤ O.card := by exact_mod_cast (by omega : 2 ≤ O.card)
    linarith only [h2,hu,he,mul_nonneg (Nat.cast_nonneg k) ha.le]
  rw [probCount_threeValued q O Z a hO hZ hv hd 1 hO1]
  change m * L ≤ (k.choose (1-O.card) : ℝ) * _
  rcases Nat.eq_zero_or_pos O.card with h|h
  · rw [h,Nat.cast_zero,zero_add] at he
    simp only [h,Nat.sub_zero,Nat.choose_one_right,pow_one]
    change m * L ≤ (k:ℝ) * (a * (1-a)^(k-1))
    rw [← mul_assoc,he]
    rcases Nat.eq_zero_or_pos k with hz | hk
    · simp [hz] at he
      rw [← he,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hb k a hk ha ha' he) h0
  · have ho : O.card = 1 := by omega
    rw [ho,Nat.cast_one] at he
    simp only [ho,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero]
    change m * L ≤ (1-a)^k
    refine le_trans hc ?_
    have hpow := one_add_mul_le_pow (a := -a) (by linarith) k
    rw [← sub_eq_add_neg] at hpow
    linarith only [he,hpow]

theorem singleton_exp (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {m : ℝ} (hm : (∑ i, p i) = m) (hu : m ≤ 1.4) :
    m * exp (-m) ≤ probCount p 1 := by
  have h0 : 0 ≤ m := hm ▸ sum_nonneg (fun i _ => (hp i).1)
  apply singleton_min p hp hm (by linarith) _ (certain_exp h0 hu)
  intro k a hk ha ha' he
  rw [← he]
  exact binomial_exp k hk ha.le ha' (he.trans_le hu)

def line (m : ℝ) := 0.513 * (5/3-m)

theorem singleton_line (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {m : ℝ} (hm : (∑ i, p i) = m) :
    m * line m ≤ probCount p 1 := by
  have h0 : 0 ≤ m := hm ▸ sum_nonneg (fun i _ => (hp i).1)
  rcases le_total m (5/3) with h|h
  · have hc : m * line m ≤ 2-m := by
      rcases le_total m 1.4 with hu | hu
      · exact (mul_le_mul_of_nonneg_left (tangent h) h0).trans (certain_exp h0 hu)
      unfold line
      nlinarith only [h0,h,hu]
    apply singleton_min p hp hm h _ hc
    intro k a hk ha ha' he
    unfold line
    rw [← he]
    exact binomial_linear k hk ha.le ha' (he.trans_le h)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos h0
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h))) (prob_nonneg hp 1)

end Reservations.Exterior.Trials
