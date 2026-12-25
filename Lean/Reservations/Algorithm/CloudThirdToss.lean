import CloudThirdWindow

/-! A simultaneous pivot bit and a fair designation. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def turn (k : ℕ) (s : J → Bool) :=
  match D.owner k with
  | none => s
  | some j => flip j s

theorem turn_eq (j : J) (s : J → Bool) : D.turn (D.ht j) s = flip j s := by
  rw [turn,(D.owner_eq _ _).mpr rfl]

def toss (k : ℕ) (x : Mask A) (s : J → Bool) (f : Mask A → (J → Bool) → ℝ) :=
  D.change D.bias k (fun y => (f y s + f y (D.turn k s))/2) x

variable (k : ℕ) (x : Mask A) (s : J → Bool)

theorem toss_const (a : ℝ) : D.toss k x s (fun _ _ => a) = a := by
  unfold toss change
  ring

theorem toss_add (f g : Mask A → (J → Bool) → ℝ) :
    D.toss k x s (fun y t => f y t + g y t) = D.toss k x s f + D.toss k x s g := by
  unfold toss change
  ring

theorem toss_mul (a : ℝ) (f : Mask A → (J → Bool) → ℝ) :
    D.toss k x s (fun y t => a*f y t) = a * D.toss k x s f := by
  unfold toss change
  ring

theorem toss_sum {B : Type} (T : Finset B) (f : B → Mask A → (J → Bool) → ℝ) :
    D.toss k x s (fun y t => ∑ i ∈ T, f i y t) = ∑ i ∈ T, D.toss k x s (f i) := by
  simp only [toss,change,← sum_add_distrib,sum_div,mul_sum]

theorem toss_mask (f : Mask A → ℝ) :
    D.toss k x s (fun y _ => f y) = D.change D.bias k f x := by
  unfold toss change
  ring

def Next (k : ℕ) (x y : Mask A) := y = x ∨ y = x + D.test k

theorem change_compare {f g : Mask A → ℝ} (h : ∀ y, D.Next k x y → f y ≤ g y) :
    D.change D.bias k f x ≤ D.change D.bias k g x :=
  let p := D.prob_bounds D.bias D.bias_range k x
  add_le_add (mul_le_mul_of_nonneg_left (h _ (.inl rfl)) (sub_nonneg.mpr p.2))
    (mul_le_mul_of_nonneg_left (h _ (.inr rfl)) p.1)

theorem toss_compare {f g : Mask A → (J → Bool) → ℝ}
    (h : ∀ y, D.Next k x y → f y s + f y (D.turn k s) ≤ g y s + g y (D.turn k s)) :
    D.toss k x s f ≤ D.toss k x s g :=
  D.change_compare k x fun y hy => by
    linarith only [h y hy]

theorem toss_cap {f : Mask A → (J → Bool) → ℝ} {r : ℝ}
    (h : ∀ y, D.Next k x y → f y s + f y (D.turn k s) ≤ 2*r) :
    D.toss k x s f ≤ r := by
  conv_rhs => rw [← D.toss_const k x s r]
  apply D.toss_compare
  intro y hy
  linarith only [h y hy]

theorem toss_event {f : Mask A → (J → Bool) → ℝ} {r : ℝ} (hr : 0 ≤ r) (js : List J)
    (h : ∀ y, D.Next k x y → f y s + f y (D.turn k s) ≤ 2*r*D.indicator (k+1) y js) :
    D.toss k x s f ≤ r*D.indicator k x js := by
  apply le_trans (b:=D.toss k x s (fun y _ => r * D.indicator (k+1) y js))
  · apply D.toss_compare
    intro y hy
    linarith only [h y hy]
  rw [D.toss_mul,D.toss_mask]
  exact mul_le_mul_of_nonneg_left (D.change_indicator _ _ _) hr

theorem next_apply {y : Mask A} (hy : D.Next k x y) {a : A} (ha : D.Below k a) :
    y a = x a := by
  rcases hy with rfl|rfl
  · rfl
  simp [ha k le_rfl]

theorem next_run {y : Mask A} (hy : D.Next k x y) :
    D.run y s (k+1) = D.run x s (k+1) := by
  refine D.agree y s _ (fun j hj => D.next_apply k x hy
    (fun l hl => D.mark_lower j _ (by omega))) (fun _ _ => rfl)

theorem next_lanes {y : Mask A} (hy : D.Next k x y) :
    D.L y s (k+1) = D.L x s (k+1) := by
  simp only [L,D.next_run k x s hy]

theorem next_falls {y : Mask A} (hy : D.Next k x y) (hk : k < D.n) {a : A}
    (ha : D.Below (k+1) a) : D.Falls y s a ↔ D.Falls x s a := by
  unfold Falls
  rw [D.stable y s ha hk,D.stable x s ha hk,D.next_lanes k x s hy]

theorem turn_run : D.run x (D.turn k s) k = D.run x s k := by
  cases ho : D.owner k with
  | none => rw [turn,ho]
  | some j =>
    obtain rfl := (D.owner_eq _ _).mp ho
    rw [turn_eq,flip_run]

theorem turn_falls (hk : k < D.n) {a : A} (ha : D.Below k a) :
    D.Falls x (D.turn k s) a ↔ D.Falls x s a := by
  unfold Falls
  rw [D.stable x (D.turn k s) ha hk.le,D.stable x s ha hk.le]
  simp only [L,D.turn_run]

theorem change_tight {a : A} (ht : D.Top k a) :
    α ≤ D.change D.bias k (miss a) x ∧ D.change D.bias k (miss a) x ≤ β := by
  have hm : miss a (x+D.test k) = 1-miss a x := by
    rw [miss_char,miss_char,D.toggled ht]
    ring
  rw [change,hm]
  obtain ⟨h₁,h₂⟩ := D.prob_tight k x
  have hsum : α+β=1 := by unfold α β; ring
  unfold miss ind
  split <;> constructor <;> linarith
end Reservations.Selection.System
