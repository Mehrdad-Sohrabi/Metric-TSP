import Reservations.CloudExteriorFit

/-! The fitting loop requires only exact rational spanning-tree marginals.
These finite sums specify the interface to a marginal evaluator. The
search for an overfull edge uses the input vector and needs no ideal law.
-/
namespace Reservations.Exterior.Trees
open Finset TSPGap
set_option maxHeartbeats 1100000
variable {n : ℕ}

def treeWeight (l : List (Edge n)) (T : Sample n) : ℚ :=
  ((1+increment n)⁻¹)^((l.filter (fun e => decide (e ∈ T.val))).length)

theorem cast_weight (l : List (Edge n)) (T : Sample n) :
    (treeWeight l T:ℝ) = Real.exp (Law.score (Law.feature (flag n)) (increment n) l T) := by
  have ha := (increment_bounds n).1
  induction l with
  | nil => simp [treeWeight,Law.score]
  | cons i l ih =>
    rw [Law.score,Law.lowerScore]
    by_cases h : i ∈ T.val
    · rw [show Law.feature (flag n) i T = 1 by simp [Law.feature,flag,h]]
      rw [mul_one,Real.exp_sub,←ih,Real.exp_log (by positivity)]
      simp [treeWeight,h,pow_succ,div_eq_mul_inv]
    · rw [show Law.feature (flag n) i T = 0 by simp [Law.feature,flag,h]]
      rw [mul_zero,sub_zero,←ih]
      simp [treeWeight,h]

theorem treeWeight_pos (l : List (Edge n)) (T : Sample n) : 0 < treeWeight l T := by
  apply Rat.cast_pos (K:=ℝ) |>.mp
  rw [cast_weight]
  exact Real.exp_pos _

noncomputable def marginal (l : List (Edge n)) (e : Edge n) : ℚ :=
  (∑ T : Sample n, if e ∈ T.val then treeWeight l T else 0) / ∑ T : Sample n, treeWeight l T

theorem cast_marginal [Nonempty (Sample n)] (l : List (Edge n)) (e : Edge n) :
    (marginal l e:ℝ) =
      (Law.gibbs (Law.score (Law.feature (flag n)) (increment n) l)).avg
        (Law.feature (flag n) e) := by
  unfold marginal Law.avg
  rw [sum_div]
  push_cast
  refine sum_congr rfl fun T _ => ?_
  by_cases h : e ∈ T.val <;>
    simp [h,Law.gibbs,Law.partition,Law.feature,flag,cast_weight]

def detector (order : List (Edge n)) (target : Edge n → ℚ)
    (eval : List (Edge n) → Edge n → ℚ) (l : List (Edge n)) : Option (Edge n) :=
  order.find? (fun e => decide (target e + increment n < eval l e))

theorem detector_spec (hn : 2 ≤ n) {y : Edge n → ℝ} (μ : TreeDist n y)
    {order : List (Edge n)} (full : ∀ e ∈ edgeFinset n, e ∈ order)
    (off : ∀ e ∈ order, e ∈ edgeFinset n)
    {target : Edge n → ℚ} (ha : ∀ e ∈ edgeFinset n, (target e:ℝ) = y e)
    {eval : List (Edge n) → Edge n → ℚ} (eq : ∀ l e, e ∈ order → eval l e = marginal l e) :
    Detects hn μ (detector order target eval) := by
  let _ := sample_nonempty hn
  intro l
  unfold detector
  let too := fun e => decide (target e + increment n < eval l e)
  have correct (e) (h : e ∈ order) :
      too e = true ↔ (asLaw μ).avg (Law.feature (flag n) e) + (increment n:ℝ) <
        (Law.gibbs (Law.score (Law.feature (flag n)) (increment n) l)).avg
          (Law.feature (flag n) e) := by
    rw [asLaw_marginal μ e (off e h),←ha e (off e h),←cast_marginal,← eq l e h]
    exact decide_eq_true_iff.trans (by norm_cast)
  cases h : order.find? too with
  | some e =>
    exact (correct e (List.mem_of_find?_eq_some h)).mp (List.find?_some h)
  | none =>
    intro e
    by_cases he : e ∈ edgeFinset n
    · exact le_of_not_gt fun bad => List.find?_eq_none.mp h e (full e he)
        ((correct e (full e he)).mpr bad)
    · have hz : Law.feature (flag n) e = fun _ => 0 := by
        funext T
        have out : e ∉ T.val := fun ht =>
          he (mem_filter.mpr ⟨mem_univ _,(mem_treeFamily.mp T.property).1 e ht⟩)
        simp [Law.feature,flag,out]
      rw [hz,Law.avg_const,Law.avg_const,zero_add]
      exact (increment_bounds n).1.le

end Reservations.Exterior.Trees
#print axioms Reservations.Exterior.Trees.detector_spec
