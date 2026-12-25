import CloudThirdCharacter

/-! Products of lower-mask tests and their one-sided means. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def window (k : ℕ) (x : Mask A) : List J → A → ℝ
  | [],a => D.upper 40 k x a 1
  | j::js,a => (window k x js a + window k x js (a+D.mark j))/2

def indicator (k : ℕ) (x : Mask A) (js : List J) := D.window k x js 0

def event (x : Mask A) : List J → ℝ
  | [] => 1
  | j::js => event x js * miss (D.mark j) x

theorem event_nonneg (x : Mask A) (js : List J) : 0 ≤ D.event x js := by
  induction js with
  | nil => simp [event]
  | cons j js ih => rw [event]; exact mul_nonneg ih (miss_bounds _ _).1

theorem window_known {k : ℕ} (x : Mask A) (js : List J) (a : A)
    (h : ∀ j ∈ js, D.Below k (D.mark j)) (ha : D.Below k a) :
    D.window k x js a = char a x * D.event x js := by
  induction js generalizing a with
  | nil => rw [window,D.upper_known ha,event,one_mul,mul_one]
  | cons j js ih =>
    have h₁ := h j List.mem_cons_self
    have h₂ := fun l (hl : l ∈ js) => h l (List.mem_cons_of_mem _ hl)
    rw [window,event,ih a h₂ ha,ih _ h₂ (D.below_add ha h₁),char_add,miss_char]
    ring

theorem indicator_known {k : ℕ} (x : Mask A) (js : List J)
    (h : ∀ j ∈ js, D.Below k (D.mark j)) : D.indicator k x js = D.event x js := by
  rw [indicator,D.window_known x js _ h (by simp [Below]),char_zero,one_mul]

theorem window_shift {k : ℕ} {t : A} (ht : D.Below k t) (x : Mask A) (hx : x t = 0)
    (js : List J) (a : A) : D.window k x js (a+t) = D.window k x js a := by
  induction js generalizing a with
  | nil => rw [window,window,D.shift_known ht x hx]
  | cons j js ih =>
    rw [window,window,ih a,add_right_comm a t,ih]

theorem indicator_shift {k : ℕ} {j : J} (ht : D.Below k (D.mark j)) (x : Mask A) (hx : x (D.mark j) = 0)
    (js : List J) : D.indicator k x (j::js) = D.indicator k x js := by
  rw [indicator,window,D.window_shift ht x hx,indicator]
  ring

theorem change_window (k : ℕ) (x : Mask A) (js : List J) (a : A) :
    D.change D.bias k (fun y => D.window (k+1) y js a) x ≤ D.window k x js a := by
  induction js generalizing a with
  | nil => exact D.change_upper _ _ _ _ _
  | cons j js ih =>
    have h := add_le_add (ih a) (ih (a+D.mark j))
    simp only [change,window] at h ⊢
    linarith only [h]

theorem change_indicator (k : ℕ) (x : Mask A) (js : List J) :
    D.change D.bias k (fun y => D.indicator (k+1) y js) x ≤ D.indicator k x js :=
  D.change_window k x js 0

theorem change_positive {k : ℕ} {f : Mask A → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Mask A) :
    0 ≤ D.change D.bias k f x :=
  let h := D.prob_bounds D.bias D.bias_range k x
  add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (hf _)) (mul_nonneg h.1 (hf _))

theorem indicator_nonneg (k : ℕ) (x : Mask A) (js : List J) : 0 ≤ D.indicator k x js := by
  generalize he : D.n - k = u
  induction u generalizing k x with
  | zero =>
    rw [D.indicator_known x js (fun j _ m hm => D.mark_below j m (by omega))]
    exact D.event_nonneg _ _
  | succ u ih =>
    exact (D.change_positive (k:=k) (fun y => ih (k+1) y (by omega)) x).trans
      (D.change_indicator _ _ _)

def tailCost : ℝ := 1/100000000000

theorem upper_cost (complete : D.Coordinates)
    (a : A) (c : ℝ) (ha : D.Below D.n a) :
    D.upper 40 0 0 a c ≤ c * D.c a + tailCost * |c| := by
  refine (D.upper_start complete 40 a c ha).trans (add_le_add le_rfl ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [tailCost]) (abs_nonneg _)

theorem window_start (complete : D.Coordinates)
    (js : List J) (a : A) (ha : D.Below D.n a) :
    D.window 0 0 js a ≤ D.E D.bias (fun x => char a x * D.event x js) + tailCost := by
  induction js generalizing a with
  | nil =>
    have h := D.upper_cost complete a 1 ha
    simpa only [window,event,one_mul,abs_one,mul_one,c,coeff] using h
  | cons j js ih =>
    have he (x : Mask A) :
        char a x * D.event x (j::js) = (char a x * D.event x js +
          char (a+D.mark j) x * D.event x js)/2 := by
      rw [event,miss_char,char_add]
      ring
    simp only [window,he,D.E_div,D.E_add]
    linarith only [ih a ha,ih (a+D.mark j) (D.below_add ha (D.mark_below j))]

theorem indicator_start (complete : D.Coordinates) (js : List J) :
    D.indicator 0 0 js ≤ D.E D.bias (fun x => D.event x js) + tailCost := by
  simpa only [indicator,char_zero,one_mul] using D.window_start complete js 0 (by simp [Below])

end Reservations.Selection.System
#print axioms Reservations.Selection.System.indicator_start
