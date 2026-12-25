import Reservations.Mandatory

/-!
# Bounding the probability of a repeated child

For a subunit mean the event of at least two successes admits a useful
Poisson comparison. We only need it up to 0.60. The proof minimizes the
sum of the first two coefficients and estimates the resulting binomial
with the logarithmic remainder retained.
-/
noncomputable section
namespace Reservations.Exterior.Single
open Finset Real TSPGap TSPGap.Bernoulli Trials
open scoped Classical
set_option maxHeartbeats 1500000
variable {Ω ι : Type} [Fintype Ω] [Fintype ι]

theorem exp_upper {x : ℝ} (h : 0 ≤ x) : exp (-x) ≤ 1-x+x^2/2 := by
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have e : 1+x+x^2/2 ≤ exp x := by
    simpa [Finset.sum_range_succ,Nat.factorial] using Real.sum_le_exp_of_nonneg h 3
  have h1 : 0 ≤ 1-x+x^2/2 := by nlinarith only [sq_nonneg (x-1)]
  linarith only [mul_le_mul_of_nonneg_left e h1,sq_nonneg (x^2)]

theorem lower_line {m : ℝ} (hm : 0 ≤ m) (hu : m ≤ 0.60) :
    1-m*(0.033+0.305*m) ≤ (1+m)*exp (-m) := by
  let f := fun t : ℝ => (1+t)*exp (-t) - 1 + t^2/2 - t^3/3 + t^4/8
  have hd (t : ℝ) : HasDerivAt f (t*(1-t+t^2/2-exp (-t))) t := by
    have d := hasDerivAt_id' t
    have p := (hasDerivAt_const t (1:ℝ)).add d
    have e := ((((p.mul d.neg.exp).sub_const 1).add ((d.pow 2).div_const 2)).sub
      ((d.pow 3).div_const 3)).add ((d.pow 4).div_const 8)
    convert e using 1
    simp only [Pi.add_apply,Pi.neg_apply]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) m)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      have h : 0 ≤ t := (interior_subset ht : t ∈ Set.Icc 0 m).1
      exact mul_nonneg h (sub_nonneg.mpr (exp_upper h))
  have hh : f 0 ≤ f m := hmono (Set.left_mem_Icc.mpr hm) (Set.right_mem_Icc.mpr hm) hm
  norm_num [f] at hh
  have hpoly : m/2-m^2/3+m^3/8 ≤ 0.033+0.305*m := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (m-0.37)),
      sq_nonneg (m-0.37),hm,hu]
  linarith only [hh,mul_le_mul_of_nonneg_left hpoly hm]

theorem binomial_zero_one {k : ℕ} {a m : ℝ} (hk : 2 ≤ k)
    (h0 : 0 < a) (h1 : a < 1) (hm : (k:ℝ)*a = m) (hu : m ≤ 0.60) :
    (1+m)*exp (-m) ≤ (1-a+m)*(1-a)^(k-1) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < 1-a := sub_pos.mpr h1
  have hma : 2*a ≤ m := by rw [← hm]; exact mul_le_mul_of_nonneg_right hk' h0.le
  let z := a*(2-m-a)/(2*(1-a))
  have hz : -m+z ≤ log ((1-a)^(k-1)) := by
    rw [Real.log_pow,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    apply le_trans _ (mul_le_mul_of_nonneg_left (log_estimate h0.le h1) (by linarith : 0 ≤ (k:ℝ)-1))
    unfold z
    rw [← hm]
    exact le_of_eq (by field_simp; ring)
  have he : exp (-m)*(1+z) ≤ (1-a)^(k-1) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      ((add_comm _ _).trans_le (add_one_le_exp z)) (exp_pos _).le) ?_
    rw [← exp_add,← Real.le_log_iff_exp_le (by positivity)]
    exact hz
  have h : 1+m ≤ (1-a+m)*(1+z) := by
    unfold z
    field_simp
    linarith only [mul_nonneg h0.le (mul_nonneg (by linarith : 0 ≤ m-a)
      (by linarith : 0 ≤ 1-m-a))]
  linarith only [mul_le_mul_of_nonneg_right h (exp_pos (-m)).le,
    mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1-a+m)]

variable [DecidableEq ι]

theorem zero_one (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {m : ℝ} (hm : (∑ i, p i) = m) (hu : m ≤ 0.60) :
    1-m*(0.033+0.305*m) ≤ probCount p 0 + probCount p 1 := by
  have h0 : 0 ≤ m := hm ▸ sum_nonneg (fun i _ => (hp i).1)
  have h1 : m ≤ (Fintype.card ι : ℝ) := by
    simpa [hm] using sum_le_sum (s := (univ : Finset ι)) (fun i _ => (hp i).2)
  let F := fun n : ℕ => (if n = 0 then (1:ℝ) else 0) + (if n = 1 then (1:ℝ) else 0)
  have eq (q : ι → ℝ) : expect F q = probCount q 0 + probCount q 1 := by
    rw [← expect_indicator,← expect_indicator]
    simp only [Bernoulli.expect,F,add_mul,sum_add_distrib]
  obtain ⟨q,hq,hqm,⟨a,ha,ha',ht⟩,hmin⟩ := exists_min_three_valued (ι := ι) F m h0 h1
  have hle := hmin p hp hm
  rw [eq,eq] at hle
  apply le_trans _ hle
  let Z := univ.filter fun i => q i = 0
  have hO : ∀ i ∈ (∅ : Finset ι), q i = 1 := by simp
  have hZ : ∀ i ∈ Z, q i = 0 := fun _ h => (mem_filter.mp h).2
  have hv : ∀ i, i ∉ (∅ : Finset ι) → i ∉ Z → q i = a := by
    intro i _ hz
    have h1' : q i ≠ 1 := by
      have h := single_le_sum (fun j _ => (hq j).1) (mem_univ i)
      linarith
    have h0' : q i ≠ 0 := fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact ((ht i).resolve_left h0').resolve_right h1'
  let k := (univ \ (∅ ∪ Z)).card
  have he := (sum_threeValued q ∅ Z a hO hZ hv (by simp)).symm.trans hqm
  simp only [card_empty,Nat.cast_zero,zero_add] at he
  change (k:ℝ)*a = m at he
  rw [probCount_threeValued q ∅ Z a hO hZ hv (by simp) 0 (by simp),
    probCount_threeValued q ∅ Z a hO hZ hv (by simp) 1 (by simp)]
  simp only [card_empty,Nat.sub_zero,Nat.choose_zero_right,Nat.choose_one_right,
    Nat.cast_one,pow_one,pow_zero,one_mul]
  change _ ≤ (1-a)^k+(k:ℝ)*(a*(1-a)^(k-1))
  rw [← mul_assoc,he]
  by_cases hk : 2 ≤ k
  · refine le_trans (lower_line h0 hu) ((binomial_zero_one hk ha ha' he hu).trans_eq ?_)
    rw [add_mul,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rcases (by omega : k=0 ∨ k=1) with h|h
  · norm_num [h] at he ⊢
    nlinarith
  · norm_num [h] at he ⊢
    nlinarith

end Reservations.Exterior.Single
