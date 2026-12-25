import CloudThirdGate

/-! A finite-depth estimator for a row vanishing in the selected span.
A translate which is a slot precludes the opposite designation. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable (k : ℕ) (x : Mask A) (s : J → Bool)

def trim (a : A) (i : J) (b : Bool) (p : ℝ) :=
  if D.Nonslot (a + D.value i (!b)) then p else 0

def wrap (js : List J) (a : A) (f : J → ℝ) :=
  if D.Below k a then ind (a ∈ D.L x s k) * D.indicator k x js else
  match D.markedLead a with
  | none => 0
  | some i => if D.Nonslot a then f i else (1/2)*D.indicator k x (i::js)

def collapseThird : ℕ → List J → A → ℝ
  | 0,js,a => D.wrap k x s js a (fun i =>
      D.gate k a i (D.L x s k) * D.indicator k x (i::js))
  | d+1,js,a => D.wrap k x s js a (fun i => (1/2)*
      (D.trim a i true (collapseThird d (i::js) (a+D.value i true)) +
       D.trim a i false (collapseThird d (i::js) (a+D.value i false))))

variable (d : ℕ) (js : List J) {a : A} {i : J}

theorem collapse_known (hk : k ≤ D.n) (ha : D.Below k a) :
    D.collapseThird k x s d js a = ind (D.Falls x s a)*D.indicator k x js := by
  cases d <;> rw [collapseThird,wrap,ite_eq_left ha,Falls,D.stable x s ha hk]

theorem collapse_unmarked (hc : D.Coordinates) (hk : k ≤ D.n) (ha : a ≠ 0)
    (ho : D.markedLead a = none) : D.collapseThird k x s d js a = 0 := by
  by_cases h : D.Below k a
  · obtain ⟨n,ht⟩ := hc _ ha
    rw [D.collapse_known k x s d js hk h,ind,ite_eq_right
      (D.unmarked x s ht (D.markedLead_empty ho ht)),zero_mul]
  cases d <;> rw [collapseThird,wrap,ite_eq_right h,ho]

theorem collapse_slot (ht : D.Top (D.ht i) a) (hk : k ≤ D.ht i) (hs : ¬D.Nonslot a) :
    D.collapseThird k x s d js a = (1/2)*D.indicator k x (i::js) := by
  have h : ¬D.Below k a := fun h => hk.not_gt (D.lower_top ht h)
  cases d <;> simp only [collapseThird,wrap,ite_eq_right h,(D.markedLead_eq _ _).mpr ht,ite_eq_right hs]

theorem collapse_base (ht : D.Top (D.ht i) a) (hk : k ≤ D.ht i) (hs : D.Nonslot a) :
    D.collapseThird k x s 0 js a = D.gate k a i (D.L x s k) * D.indicator k x (i::js) := by
  have h : ¬D.Below k a := fun h => hk.not_gt (D.lower_top ht h)
  simp only [collapseThird,wrap,ite_eq_right h,(D.markedLead_eq _ _).mpr ht,ite_eq_left hs]

theorem collapse_more (ht : D.Top (D.ht i) a) (hk : k ≤ D.ht i) (hs : D.Nonslot a) :
    D.collapseThird k x s (d+1) js a = (1/2) *
      (D.trim a i true (D.collapseThird k x s d (i::js) (a+D.value i true)) +
       D.trim a i false (D.collapseThird k x s d (i::js) (a+D.value i false))) := by
  have h : ¬D.Below k a := fun h => hk.not_gt (D.lower_top ht h)
  simp only [collapseThird,wrap,ite_eq_right h,(D.markedLead_eq _ _).mpr ht,ite_eq_left hs]

theorem trim_mono (a : A) (i : J) (b : Bool) {p q : ℝ} (h : p ≤ q) :
    D.trim a i b p ≤ D.trim a i b q := by
  unfold trim
  split <;> first | exact h | exact le_rfl

theorem trim_nonneg (a : A) (i : J) (b : Bool) {p : ℝ} (h : 0 ≤ p) :
    0 ≤ D.trim a i b p := by
  unfold trim
  split <;> first | exact h | exact le_rfl

theorem toss_trim (a : A) (i : J) (b : Bool) (f : Mask A → (J → Bool) → ℝ) :
    D.toss k x s (fun y t => D.trim a i b (f y t)) =
      D.trim a i b (D.toss k x s f) := by
  unfold trim
  split <;> simp only [toss_const]

theorem paired_trim (ht : D.Top (D.ht i) a) (b : Bool) :
    ind (D.Allowed x s i)*ind (D.Falls x s (a+D.value i b)) ≤
    miss (D.mark i) x * D.trim a i b (ind (D.Falls x s (a+D.value i b))) := by
  rw [trim]
  split
  · exact mul_le_mul_of_nonneg_right
      (ind_imp (fun h => h.1 : D.Allowed x s i → x (D.mark i) = 0)) (ind_nonneg _)
  next hs =>
    unfold Nonslot at hs
    push Not at hs
    obtain ⟨l,c,he⟩ := hs
    have hn : D.Allowed x s i → ¬ D.Falls x s (a+D.value i b) := by
      intro ha hf
      have eq := (D.repr_from ht (!b) c he).1
      rw [eq,add_right_comm,add_comm (D.value _ _),D.partner] at hf
      have low : D.Below (D.ht i) (D.value l c) := he ▸ D.translate i ht (!b)
      have hx := D.below_add (D.mark_lower i) low
      exact ha.2.2 (D.slot l c) ((D.stable x s hx (D.bound i).le).mp hf)
    by_cases ha : D.Allowed x s i
    · simp [ind,hn ha]
    simp [ind,ha]

theorem collapse_positive (hc : D.Coordinates) (hk : k ≤ D.n) (ha : a ≠ 0) :
    0 ≤ D.collapseThird k x s d js a := by
  induction d generalizing js a
  all_goals
    by_cases h : D.Below k a
    · rw [D.collapse_known k x s _ _ hk h]
      exact mul_nonneg (ind_nonneg _) (D.indicator_nonneg _ _ _)
    cases ho : D.markedLead a
    · rw [D.collapse_unmarked _ _ _ _ _ hc hk ha ho]
    rename_i i
    have ht := (D.markedLead_eq a i).mp ho
    have hi : k ≤ D.ht i := le_of_not_gt fun h' => h (fun l hl => ht.1 _ (h'.trans_le hl))
    by_cases hs : ¬D.Nonslot a
    · rw [D.collapse_slot k x s _ _ ht hi hs]
      exact mul_nonneg (by norm_num) (D.indicator_nonneg _ _ _)
    replace hs := not_not.mp hs
  · rw [D.collapse_base k x s js ht hi hs]
    exact mul_nonneg (D.gate_range _ _ _ _).1 (D.indicator_nonneg _ _ _)
  rename_i d ih
  rw [D.collapse_more k x s d js ht hi hs]
  exact mul_nonneg (by norm_num) (add_nonneg
    (D.trim_nonneg _ _ _ (ih _ (D.translate_ne hs i true)))
    (D.trim_nonneg _ _ _ (ih _ (D.translate_ne hs i false))))
end Reservations.Selection.System
