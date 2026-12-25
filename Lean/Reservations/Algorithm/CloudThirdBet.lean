import CloudThirdCollapse

/-! The collapse estimator is nonincreasing in conditional mean. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable (k : ℕ) (x : Mask A) (s : J → Bool) (d : ℕ) (js : List J) {a : A} {i : J}

theorem collapse_toss_final (ht : D.Top (D.ht i) a) {r : ℝ} (hr : 0 ≤ r)
    (hf : ind (D.Falls x s a)+ind (D.Falls x (flip i s) a) ≤
      2*r*miss (D.mark i) x) :
    D.toss (D.ht i) x s (fun y t => D.collapseThird (D.ht i+1) y t d js a) ≤
      r*D.indicator (D.ht i) x (i::js) := by
  apply D.toss_event _ x s hr
  intro y hy
  rw [D.turn_eq]
  simp only [D.collapse_known _ _ _ _ _ (D.bound i) ht.1,
      D.next_falls _ x _ hy (D.bound i) ht.1,← add_mul]
  by_cases hx : x (D.mark i) = 0
  · have h : y (D.mark i) = 0 := (D.next_apply _ x hy (D.mark_lower i)).trans hx
    rw [D.indicator_shift (fun l hl => D.mark_lower i _ (by omega)) y h]
    rw [show miss (D.mark i) x = 1 from ite_eq_left hx,mul_one] at hf
    exact mul_le_mul_of_nonneg_right hf (D.indicator_nonneg _ _ _)
  rw [show miss (D.mark i) x = 0 from ite_eq_right hx,mul_zero] at hf
  exact (mul_nonpos_of_nonpos_of_nonneg hf (D.indicator_nonneg _ _ _)).trans
    (mul_nonneg (by positivity) (D.indicator_nonneg _ _ _))

theorem trim_times (a : A) (i : J) (b : Bool) (p q : ℝ) :
    D.trim a i b (p*q) = D.trim a i b p*q := by
  unfold trim
  split <;> simp

theorem collapse_toss_here (ht : D.Top (D.ht i) a) :
    D.toss (D.ht i) x s (fun y t => D.collapseThird (D.ht i+1) y t d js a) ≤
      D.collapseThird (D.ht i) x s d js a := by
  by_cases hs : D.Nonslot a
  · cases d with
    | zero =>
      rw [D.collapse_base _ _ _ _ ht le_rfl hs]
      exact D.collapse_toss_final _ _ _ _ ht (D.gate_range _ _ _ _).1 (D.gate_final x s a i ht)
    | succ d =>
      rw [D.collapse_more _ _ _ _ _ ht le_rfl hs,
        D.collapse_known _ _ _ d _ (D.bound i).le (D.translate i ht true),
        D.collapse_known _ _ _ d _ (D.bound i).le (D.translate i ht false),
        D.trim_times,D.trim_times,← add_mul,← mul_assoc]
      apply D.collapse_toss_final _ _ _ _ ht
      · exact mul_nonneg (by norm_num) (add_nonneg
          (D.trim_nonneg _ _ _ (ind_nonneg _)) (D.trim_nonneg _ _ _ (ind_nonneg _)))
      rw [D.paired x s i ht]
      linarith only [D.paired_trim x s ht true,D.paired_trim x s ht false]
  rw [D.collapse_slot _ _ _ d _ ht le_rfl hs]
  apply D.collapse_toss_final _ _ _ _ ht (by norm_num)
  have h := (D.pair_cap x s i ht).trans (ind_imp
    (fun ha => ha.1 : D.Allowed x s i → x (D.mark i) = 0))
  change _ ≤ miss (D.mark i) x at h
  linarith only [h]

theorem collapse_toss_before (ht : D.Top (D.ht i) a) (hk : k < D.ht i)
    (hs : D.Nonslot a) :
    D.toss k x s (fun y t => D.collapseThird (k+1) y t 0 js a) ≤
      D.collapseThird k x s 0 js a := by
  simp only [D.collapse_base _ _ _ js ht hk hs,D.collapse_base k x s js ht hk.le hs]
  apply D.toss_event k x s (D.gate_range _ _ _ _).1
  intro y hy
  rw [D.next_lanes k x s hy,D.next_lanes k x (D.turn k s) hy,← add_mul]
  exact mul_le_mul_of_nonneg_right (D.gate_pair k x s a i) (D.indicator_nonneg _ _ _)

theorem collapse_toss (hc : D.Coordinates) (hk : k < D.n) (ha : a ≠ 0) :
    D.toss k x s (fun y t => D.collapseThird (k+1) y t d js a) ≤ D.collapseThird k x s d js a := by
  induction d generalizing js a
  all_goals
    by_cases h : D.Below k a
    · have h' : D.Below (k+1) a := fun l hl => h _ (by omega)
      rw [D.collapse_known _ _ _ _ _ hk.le h]
      apply D.toss_event _ _ _ (ind_nonneg _)
      intro y hy
      simp only [D.collapse_known _ _ _ _ _ hk h',D.next_falls _ x _ hy hk h',
        D.turn_falls k x s hk h]
      exact le_of_eq (by ring)
    cases ho : D.markedLead a
    · simp only [D.collapse_unmarked _ _ _ _ _ hc hk ha ho,
        D.collapse_unmarked _ _ _ _ _ hc hk.le ha ho,D.toss_const,le_refl]
    rename_i i
    have ht := (D.markedLead_eq a i).mp ho
    have hi : k ≤ D.ht i := le_of_not_gt fun h' => h (fun l hl => ht.1 _ (h'.trans_le hl))
    rcases hi.eq_or_lt with rfl|hi
    · exact D.collapse_toss_here _ _ _ _ ht
    by_cases hs : ¬D.Nonslot a
    · simp only [D.collapse_slot _ _ _ _ _ ht hi hs,D.collapse_slot k _ _ _ _ ht hi.le hs,
        D.toss_mul,D.toss_mask]
      exact mul_le_mul_of_nonneg_left (D.change_indicator _ _ _) (by norm_num)
    replace hs := not_not.mp hs
  · exact D.collapse_toss_before _ _ _ _ ht hi hs
  rename_i d ih aux
  simp only [D.collapse_more _ _ _ d js ht hi hs,D.collapse_more k x s d js ht hi.le hs,
    D.toss_mul,D.toss_add,D.toss_trim]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (D.trim_mono _ _ _ (ih _ (D.translate_ne hs i true)))
    (D.trim_mono _ _ _ (ih _ (D.translate_ne hs i false)))) (by norm_num)
end Reservations.Selection.System
#print axioms Reservations.Selection.System.collapse_toss
