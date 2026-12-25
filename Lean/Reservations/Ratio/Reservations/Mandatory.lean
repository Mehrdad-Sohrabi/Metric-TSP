import Reservations.LinearShare
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A sublist of a mandatory exit count

The count of all exits is positive, so at least one parameter of its
Bernoulli rank law equals one. A single exit is thus uncommon. If a
sublist is empty then either the complementary count is at least two
or it is the unique exit, and the latter term is controlled by negative
association with the labels off the cut.
-/
noncomputable section
namespace Reservations.Exterior.Single
open Finset TSPGap Real Trees Trials Polynomial
open Reservations.Exterior.Trees.Count
open scoped Classical
set_option maxHeartbeats 1500000
variable {Ω ι : Type} [Fintype Ω] [Fintype ι]

def empty (N : ℕ) : ℝ := if N = 0 then 1 else 0

theorem absent {a : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (S : Finset ι) :
    ∏ i ∈ S, (1-a i) ≤ exp (-(∑ i ∈ S, a i)) := by
  rw [← sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => sub_nonneg.mpr (ha i).2)
    (fun i _ => by linarith only [add_one_le_exp (-a i)])

theorem empty_cost (q : Law Ω) (N : Ω → ℕ) (ht : IndependentSum q N) :
    q.avg (fun w => empty (N w)) ≤ exp (- q.avg (fun w => (N w:ℝ))) := by
  obtain ⟨J,_,a,ha,he⟩ := ht
  have h := absent ha univ
  rw [← trials_mean,← he,gen_mean] at h
  unfold empty
  rw [← coefficient q N 0,he,coeff_zero_eq_eval_zero,trials_eval]
  simpa only [mul_zero,zero_add] using h

theorem one_cost (q : Law Ω) (N : Ω → ℕ) (ht : IndependentSum q N) (hn : ∀ w, 0 < N w) :
    q.avg (fun w => yes (N w)) ≤ exp (1-q.avg (fun w => (N w:ℝ))) := by
  obtain ⟨J,_,a,ha,he⟩ := ht
  have hz : ∏ i, (1-a i) = 0 := by
    have h := congrArg (Polynomial.eval 0) he
    rw [gen_eval,trials_eval] at h
    rw [show (fun w => (0:ℝ)^N w) = fun _ => 0 from funext fun w => zero_pow (hn w).ne'] at h
    simp only [q.avg_const,mul_zero,zero_add] at h
    exact h.symm
  obtain ⟨j,hj,ha'⟩ := prod_eq_zero_iff.mp hz
  have hj1 : a j = 1 := by linarith
  have h := absent ha (univ.erase j)
  rw [sum_erase_eq_sub hj,← trials_mean,← he,gen_mean,hj1,neg_sub] at h
  change q.avg (fun w => if N w = 1 then (1:ℝ) else 0) ≤ _
  rw [← coefficient,he]
  have eq : (trials a).coeff 1 = (derivative (trials a)).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    norm_num
  rw [eq,trials,derivative_prod_finset,eval_finsetSum,sum_eq_single_of_mem _ hj]
  · simpa [eval_prod,hj1] using h
  · intro i _ hi
    rw [eval_mul,eval_prod]
    simp
    exact .inl (prod_eq_zero (mem_erase.mpr ⟨hi.symm,hj⟩) ha')

theorem exp_164 : 5.11 ≤ exp (1.64:ℝ) := by
  have h : (1.02:ℝ)^32 ≤ exp 0.64 := by
    have h1 : (1.02:ℝ) ≤ exp 0.02 := by linarith only [add_one_le_exp (0.02:ℝ)]
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.02) h1 32
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2 ⊢
    exact h2
  rw [show (1.64:ℝ) = 1 + 0.64 by norm_num,exp_add]
  exact le_trans (by norm_num) (mul_le_mul exp_one_gt_d9.le h (by norm_num) (exp_pos _).le)

theorem small_absent {M : ℝ} (h : 0 ≤ M) (h' : M ≤ 1.64) :
    exp (-M) ≤ 1 - 0.489*M := by
  have hl : exp (-1.64:ℝ) ≤ 1 - 0.489*1.64 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [exp_164]
  have hc := convexOn_exp.2 (Set.mem_univ (-1.64:ℝ)) (Set.mem_univ (0:ℝ))
      (show 0 ≤ M*25/41 by positivity) (show 0 ≤ 1-M*25/41 by linarith) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
    show M*25/41*(-1.64) = -M by ring,exp_zero] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left hl h]

theorem large_absent {M p : ℝ} (h : 1.64 ≤ M) (h' : M+0.36 ≤ p) :
    0.978*M ≤ p*(1-exp (-M)) := by
  have hm : 0 ≤ M := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr hm))))
  have hp : M-0.64 ≤ exp (M-1.64) := by linarith only [add_one_le_exp (M-1.64)]
  have he : 5.11*(M-0.64) ≤ exp M := by
    have h1 := mul_le_mul exp_164 hp (by linarith) (exp_pos _).le
    rwa [← exp_add,add_sub_cancel] at h1
  rw [exp_neg]
  have hb : M+0.36 ≤ (0.022*M+0.36)*exp M := by
    linarith only [h,he,mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (by linarith : (5.11:ℝ) ≤ exp M))]
  field_simp
  linarith only [hb]

theorem other_absent {y p : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 0.36) (hp : 2 ≤ p) (hp' : p ≤ 4) :
    0.978*(p-y) ≤ p*(1-(y*exp (1-p)+y*y/2)) := by
  have hp1 : 0 < p-1 := by linarith
  have h0 : exp (1-p) ≤ 0.368/(p-1) := by
    rw [le_div_iff₀ hp1,show 1-p = -(p-1) by ring,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    have h1 : p-1 ≤ exp (p-2) := by linarith only [add_one_le_exp (p-2)]
    have h2 := mul_le_mul exp_one_gt_d9.le h1 hp1.le (exp_pos _).le
    rw [← exp_add,show 1+(p-2) = p-1 by ring] at h2
    linarith only [h2,hp]
  have h1 : p*(0.368/(p-1)) + 0.12*p ≤ 0.978 := by
    rw [← le_sub_iff_add_le,← mul_div_assoc,div_le_iff₀ hp1]
    linarith only [hp,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp')]
  have hp0 : 0 ≤ p := by linarith
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 hp0) hy,
    mul_le_mul_of_nonneg_left h1 hy,mul_le_mul_of_nonneg_left hy' (mul_nonneg hp0 hy),
    mul_le_mul_of_nonneg_left hy' hp0,hp]

end Reservations.Exterior.Single
