import Reservations.Quartic

/-! One-sided conditional estimates of characters. The unresolved tail is
bounded by its full mass. Revealing a bit can only improve this bound
in conditional mean, so truncation costs are charged only at the start. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def markedLead (a : A) : Option J :=
  if h : ∃ j, D.Top (D.ht j) a then some h.choose else none

theorem markedLead_eq (a : A) (j : J) :
    D.markedLead a = some j ↔ D.Top (D.ht j) a := by
  unfold markedLead
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ h.choose_spec, fun ht => D.inj (D.unique_top h.choose_spec ht)⟩
  next h => exact ⟨(fun eq => nomatch eq),fun ht => (h ⟨j,ht⟩).elim⟩

theorem markedLead_empty {a : A} (he : D.markedLead a = none)
    {k : ℕ} (ht : D.Top k a) : D.owner k = none := by
  cases ho : D.owner k with
  | none => rfl
  | some j =>
    obtain rfl := (D.owner_eq k j).mp ho
    rw [(D.markedLead_eq a j).mpr ht] at he
    contradiction

theorem Below.step {k : ℕ} {a : A} (ha : D.Below (k+1) a) (hn : ¬D.Below k a) :
    D.Top k a := by
  refine ⟨ha,?_⟩
  rcases binary (D.test k a) with h|h
  · apply False.elim ∘ hn
    intro m hm
    rcases hm.eq_or_lt with rfl|hl
    · exact h
    exact ha _ hl
  exact h

def upper : ℕ → ℕ → Mask A → A → ℝ → ℝ
  | 0,k,x,a,c => if D.Below k a then c*char a x else |c|
  | d+1,k,x,a,c => if D.Below k a then c*char a x else
    match D.markedLead a with
    | none => 0
    | some j => D.bias j / 2 *
      (upper d k x (a+D.value j true) (-c) + upper d k x (a+D.value j false) (-c))

theorem upper_known {k : ℕ} {a : A} (h : D.Below k a) (d : ℕ) (x : Mask A) (c : ℝ) :
    D.upper d k x a c = c*char a x := by
  cases d <;> rw [upper,ite_eq_left h]

theorem upper_node {k : ℕ} {a : A} (h : ¬D.Below k a) (d : ℕ) (x : Mask A) (c : ℝ)
    {j : J} (hj : D.Top (D.ht j) a) :
    D.upper (d+1) k x a c = D.bias j / 2 *
      (D.upper d k x (a+D.value j true) (-c) + D.upper d k x (a+D.value j false) (-c)) := by
  rw [upper,ite_eq_right h,(D.markedLead_eq _ _).mpr hj]

theorem shift_known {k : ℕ} {t : A} (ht : D.Below k t) (x : Mask A) (hx : x t = 0)
    (d : ℕ) (a : A) (c : ℝ) : D.upper d k x (a+t) c = D.upper d k x a c := by
  induction d generalizing a c
  all_goals
    have below : D.Below k (a+t) ↔ D.Below k a := by
      simp only [Below,map_add]
      exact ⟨fun h i hi => by simpa [ht i hi] using h i hi,
        fun h i hi => by simp [h i hi,ht i hi]⟩
    by_cases h : D.Below k a
    · rw [D.upper_known (below.mpr h),D.upper_known h,char_add]
      simp [char,hx]
    rw [upper,upper,ite_eq_right (below.not.mpr h),ite_eq_right h]
  rename_i d ih
  have eq : D.markedLead (a+t) = D.markedLead a := by
    apply Option.ext
    intro j
    rw [D.markedLead_eq,D.markedLead_eq]
    have hl : D.Top (D.ht j) a → k ≤ D.ht j := fun ha =>
      le_of_not_gt fun bad => h (fun l he => ha.1 l (bad.trans_le he))
    have hl' : D.Top (D.ht j) (a+t) → k ≤ D.ht j := fun ha =>
      le_of_not_gt fun bad => h (below.mp (fun l he => ha.1 l (bad.trans_le he)))
    constructor
    · intro ha
      have hlow : D.Below (D.ht j) t := fun l he => ht _ ((hl' ha).trans he)
      simpa only [add_assoc,double_zero,add_zero] using D.add_lower_top ha hlow
    exact fun ha => D.add_lower_top ha (fun l he => ht _ ((hl ha).trans he))
  rw [eq]
  cases D.markedLead a with
  | none => rfl
  | some j => simp only [add_right_comm a t,ih]

theorem half_bias (j : J) : D.bias j ≤ 1/2 := by
  rcases D.bias_cases j with h|h <;> rw [h] <;> norm_num [q,sig]

omit [AddCommGroup A] [Module F A] in
private theorem half_nonneg_of {a : ℝ} (h : 0 ≤ a) : 0 ≤ a/2 := by positivity

theorem char_bound (x : Mask A) (a : A) (c : ℝ) : |c * char a x| ≤ |c| := by
  rw [abs_mul]
  unfold char
  split <;> simp

theorem upper_bound (d k : ℕ) (x : Mask A) (a : A) (c : ℝ) : |D.upper d k x a c| ≤ |c| := by
  induction d generalizing a c with
  | zero =>
    rw [upper]
    split
    · exact char_bound _ _ _
    simp
  | succ d ih =>
    rw [upper]
    split
    · exact char_bound _ _ _
    cases D.markedLead a with
    | none => simp
    | some j =>
      rw [abs_mul,abs_of_nonneg (half_nonneg_of (D.bias_range _).1)]
      refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (add_le_add (ih _ _) (ih _ _))) (half_nonneg_of (D.bias_range _).1)).trans ?_
      rw [abs_neg]
      linarith only [mul_le_mul_of_nonneg_right (D.bias_range j).2 (abs_nonneg c)]

theorem change_upper (d k : ℕ) (x : Mask A) (a : A) (c : ℝ) :
    D.change D.bias k (fun y => D.upper d (k+1) y a c) x ≤ D.upper d k x a c := by
  induction d generalizing a c
  all_goals
    by_cases h : D.Below k a
    · have he : D.Below (k+1) a := fun l hl => h _ (by omega)
      rw [change,D.upper_known h]
      simp only [D.upper_known he,D.earlier_char h k le_rfl]
      exact le_of_eq (by ring)
    obtain ⟨hp,hq⟩ := D.prob_bounds D.bias D.bias_range k x
  ·
      rw [upper,ite_eq_right h,change]
      have h₁ := (abs_le.mp (D.upper_bound 0 (k+1) x a c)).2
      have h₂ := (abs_le.mp (D.upper_bound 0 (k+1) (x+D.test k) a c)).2
      linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hq),
        mul_le_mul_of_nonneg_left h₂ hp]
  rename_i d ih
  by_cases he : D.Below (k+1) a
  · have ht := Below.step D he h
    simp only [D.upper_known he]
    cases ho : D.owner k with
    | none =>
      have hn : D.markedLead a = none := by
        cases eq : D.markedLead a with
        | none => rfl
        | some j =>
          have hj := (D.markedLead_eq a j).mp eq
          rw [(D.owner_eq _ j).mpr (D.unique_top hj ht)] at ho
          contradiction
      rw [change,upper,ite_eq_right h,D.toggled ht,prob,ho,hn]
      exact le_of_eq (by dsimp only; ring)
    | some j =>
      obtain rfl := (D.owner_eq k j).mp ho
      rw [D.upper_node h _ _ _ ht,D.upper_known (D.translate _ ht true),
        D.upper_known (D.translate _ ht false)]
      have hm := D.char_update D.bias j ht x
      unfold change at *
      linarith only [congrArg (c*·) hm]
  cases ho : D.markedLead a with
  | none =>
    simp only [change,upper,ite_eq_right h,ite_eq_right he,ho,mul_zero,add_zero,le_refl]
  | some j =>
    have ht := (D.markedLead_eq a j).mp ho
    simp only [D.upper_node h d _ c ht, D.upper_node he d _ c ht,change]
    have hm := mul_le_mul_of_nonneg_left
      (add_le_add (ih (a+D.value j true) (-c)) (ih (a+D.value j false) (-c)))
      (half_nonneg_of (D.bias_range j).1)
    unfold change at hm
    linarith only [hm]

theorem coeff_abs (a : A) : |D.c a| ≤ 1 := by
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [c,coeff,← D.E_const D.bias (-1)]
    apply D.ev_mono D.bias D.bias_range
    intro x
    unfold char
    split <;> norm_num
  rw [c,coeff,← D.E_const D.bias 1]
  apply D.ev_mono D.bias D.bias_range
  intro x
  unfold char
  split <;> norm_num

theorem upper_start (complete : D.Coordinates)
    (d : ℕ) (a : A) (c : ℝ) (ha : D.Below D.n a) :
    D.upper d 0 0 a c ≤ c * D.c a + (1/2)^d * (2 * |c|) := by
  induction d generalizing a c with
  | zero =>
    have h := (abs_le.mp (D.upper_bound 0 0 0 a c)).2
    have h' := (abs_le.mp (show |c * D.c a| ≤ |c| by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (D.coeff_abs a))).1
    linarith only [h,h']
  | succ d ih =>
    by_cases hz : a = 0
    · subst a
      rw [D.upper_known (show D.Below 0 0 by simp [Below]),char_zero,System.c,D.coeff_zero]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨k,ht⟩ := complete a hz
    have hn : ¬D.Below 0 a := fun h => zero_ne_one ((h k (Nat.zero_le k)).symm.trans ht.2)
    cases ho : D.markedLead a with
    | none =>
      rw [upper,ite_eq_right hn,ho,System.c,D.unmarked_zero D.bias (D.lower_top ht ha)
        ht (D.markedLead_empty ho ht),mul_zero,zero_add]
      exact show (0:ℝ) ≤ _ by positivity
    | some j =>
      have hj := (D.markedLead_eq _ _).mp ho
      have hi (b : Bool) := ih (a+D.value j b) (-c) (D.below_add ha (D.value_below j b))
      rw [D.upper_node hn _ _ _ hj,System.c,D.coeff_step D.bias j hj,pow_succ]
      have h := mul_le_mul_of_nonneg_left (add_le_add (hi true) (hi false)) (D.bias_range j).1
      simp only [System.c,abs_neg] at h
      linarith only [h,mul_le_mul_of_nonneg_right (D.half_bias j)
        (show 0 ≤ (1/2:ℝ)^d * |c| by positivity)]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.upper_start
