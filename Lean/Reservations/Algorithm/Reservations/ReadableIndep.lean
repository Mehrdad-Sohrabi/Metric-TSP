import Reservations.MeanLower33
import Reservations.NeedLocality

/-!
# Independence of readable functions from rows and coins above their level

The pivot scan draws one fair bit per coordinate under the uniform mask (`D.E 0`). A function
that is `Earlier L` (does not see the coordinates from `L` on) is orthogonal to the character of
every row with a top in `[L, n)` (`E_mul_char_zero`: flip the top bit). Hence, for rows all of
whose nonzero combinations have such a top (`HighRows`), the rows' bits are uniform and independent
of the function (`E_mul_table`). Together with the coins of owners from level `L` on
(`sum_mul_coins`), a `Readable L` draw is independent of any function of those rows and coins
(`mean_mul_readable`). This is the manuscript's "fresh pivots" step for sources that depend on the
plan's needs, which are only known to be readable at their owner's level.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

/-- A row with a top in `[L, n)` is orthogonal to every function earlier than `L`. -/
theorem E_mul_char_zero {L T : ℕ} {G : Mask A → ℝ} (hG : D.Earlier L G) {a : A}
    (ha : D.Top T a) (hLT : L ≤ T) (hT : T < D.n) :
    D.E 0 (fun x => G x * char a x) = 0 := by
  have hE : D.Earlier (T+1) (fun x => G x * char a x) := by
    intro l hl x
    simp only
    rw [hG l (by omega) x, D.earlier_char ha.1 l hl x]
  have h0 : D.Earlier T (fun _ => (0:ℝ)) := fun _ _ _ => rfl
  calc D.E 0 (fun x => G x * char a x) = D.E 0 (fun _ => (0:ℝ)) := by
        apply D.E_step 0 hT hE h0
        intro x
        have hp : D.prob 0 T x = 1/2 := by
          unfold prob
          cases D.owner T <;> simp
        rw [change, hp, D.toggled ha, hG T hLT x]
        ring
    _ = 0 := D.E_const 0 0

/-- Rows all of whose nonzero combinations have a top in `[L, n)`. -/
def HighRows {R : Type} [Fintype R] (L : ℕ) (r : R → A) : Prop :=
  ∀ u : R → F, u ≠ 0 → ∃ T, L ≤ T ∧ T < D.n ∧ D.Top T (combination r u)

theorem E_mul_phase {R : Type} [Fintype R] {L : ℕ} {r : R → A} (hr : D.HighRows L r)
    {G : Mask A → ℝ} (hG : D.Earlier L G) (u : R → F) :
    D.E 0 (fun x => G x * phase (form u (observe r x))) = if u = 0 then D.E 0 G else 0 := by
  by_cases h : u = 0
  · subst h
    simp [form, phase]
  · rw [ite_eq_right h]
    obtain ⟨T, hL, hT, top⟩ := hr u h
    simp only [char_form]
    exact D.E_mul_char_zero hG top hL hT

theorem E_mul_atom {R : Type} [Fintype R] {L : ℕ} {r : R → A} (hr : D.HighRows L r)
    {G : Mask A → ℝ} (hG : D.Earlier L G) (w : R → F) :
    D.E 0 (fun x => G x * if observe r x = w then (Fintype.card (R → F) : ℝ) else 0) = D.E 0 G := by
  have aux (x : Mask A) : G x * (if observe r x = w then (Fintype.card (R → F) : ℝ) else 0) =
      ∑ u, G x * phase (form u (observe r x)) * phase (form u w) := by
    rw [← orthogonal, mul_sum]
    simp only [mul_assoc]
  rw [funext aux, D.E_sum 0 univ (fun u x => G x * phase (form u (observe r x)) * phase (form u w))]
  simp only [D.E_mul', D.E_mul_phase hr hG, ite_mul, zero_mul]
  simp [phase, form]

/-- Rows with high tops are uniform and independent of an earlier function. -/
theorem E_mul_table {R : Type} [Fintype R] {L : ℕ} {r : R → A} (hr : D.HighRows L r)
    {G : Mask A → ℝ} (hG : D.Earlier L G) (g : (R → F) → ℝ) :
    D.E 0 (fun x => G x * g (observe r x)) =
      D.E 0 G * (∑ w, g w) / (Fintype.card (R → F) : ℝ) := by
  have hp : (Fintype.card (R → F) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hp, ← D.E_mul']
  have eq (x : Mask A) : G x * g (observe r x) * Fintype.card (R → F) =
      ∑ w, g w * (G x * if observe r x = w then (Fintype.card (R → F) : ℝ) else 0) := by
    simp [mul_ite, mul_comm, mul_left_comm]
  rw [funext eq, D.E_sum 0 univ (fun w x => g w * (G x * if observe r x = w then
    (Fintype.card (R → F) : ℝ) else 0))]
  simp only [D.E_mul, D.E_mul_atom hr hG]
  rw [← sum_mul, mul_comm]

variable [Fintype J]

/-- Coins of owners at or above `L` are independent of a draw that reads only coins below `L`. -/
theorem sum_mul_coins {L : ℕ} {f : (J → Bool) → ℝ}
    (hf : ∀ s s', (∀ i, D.ht i < L → s i = s' i) → f s = f s')
    {U : Type} [Fintype U] (j : U → J) (hj : Function.Injective j) (hjL : ∀ u, L ≤ D.ht (j u))
    (g : (U → Bool) → ℝ) :
    (∑ s : J → Bool, f s * g (s ∘ j)) = (∑ s, f s) * (∑ w, g w) / samples U := by
  have eq (w : U → Bool) :
      (∑ s : J → Bool, f s * g (s ∘ j)) = ∑ s : J → Bool, f s * g (rotate (s ∘ j) w) := by
    let t := Function.extend j w (fun _ => false)
    rw [← Equiv.sum_comp (rotate t) (fun s => f s * g (s ∘ j))]
    refine sum_congr rfl fun s _ => ?_
    have hs : f (rotate t s) = f s := by
      apply hf
      intro i hi
      have hi' : ∀ u, j u ≠ i := fun u e => by have := hjL u; rw [e] at this; omega
      have : t i = false := by
        unfold t
        rw [Function.extend_apply' _ _ _ (fun ⟨u, hu⟩ => hi' u hu)]
      simp [rotate, this]
    rw [hs]
    congr 1
    apply congrArg g
    funext u
    simp [rotate, t, hj.extend_apply, Bool.xor_comm]
  have h := sum_congr (s₁ := univ) rfl (fun w _ => eq w)
  rw [sum_const, sum_comm (s := (univ : Finset (U → Bool))) (t := (univ : Finset (J → Bool)))] at h
  have hh (s : J → Bool) : ∑ w, f s * g (rotate (s ∘ j) w) = f s * ∑ w, g w := by
    rw [← mul_sum]
    congr 1
    exact Equiv.sum_comp (rotate (s ∘ j)) g
  simp only [hh, card_univ, nsmul_eq_mul] at h
  rw [← sum_mul] at h
  unfold samples
  have hc : (0:ℝ) < (Fintype.card (U → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp
  linarith

/-- **Independence of a readable draw from rows and coins above its level.** -/
theorem mean_mul_readable {L : ℕ} {f : Draw J A} (hf : D.Readable L f)
    {R : Type} [Fintype R] {r : R → A} (hr : D.HighRows L r)
    {U : Type} [Fintype U] (j : U → J) (hj : Function.Injective j) (hjL : ∀ u, L ≤ D.ht (j u))
    (g : (R → F) → (U → Bool) → ℝ) :
    D.mean (fun x s => f x s * g (observe r x) (s ∘ j)) =
      D.mean f * D.mean (fun x s => g (observe r x) (s ∘ j)) := by
  have coin (x : Mask A) :
      (∑ s : J → Bool, f x s * g (observe r x) (s ∘ j)) =
        (∑ s, f x s) * (∑ t, g (observe r x) t) / samples U :=
    D.sum_mul_coins (f := f x) (fun s s' e => hf.2 x s s' e) j hj hjL (g (observe r x))
  have coin1 (x : Mask A) :
      (∑ s : J → Bool, g (observe r x) (s ∘ j)) = samples J * (∑ t, g (observe r x) t) / samples U := by
    have := D.sum_mul_coins (L := L) (f := fun _ => (1:ℝ)) (fun _ _ _ => rfl) j hj hjL
      (g (observe r x))
    simpa [samples] using this
  have hG : D.Earlier L (fun x => (∑ s : J → Bool, f x s) / samples J) := by
    intro l hl x
    simp only
    congr 1
    exact sum_congr rfl fun s _ => hf.1 l hl x s
  have h1 := D.E_mul_table hr hG (fun w => (∑ t, g w t) / samples U)
  have h2 := D.E_mul_table hr (G := fun _ => (1:ℝ)) (fun _ _ _ => rfl)
    (fun w => (∑ t, g w t) / samples U)
  have L1 : (fun x => (∑ s : J → Bool, f x s * g (observe r x) (s ∘ j)) / samples J) =
      (fun x => (∑ s : J → Bool, f x s) / samples J * ((∑ t, g (observe r x) t) / samples U)) := by
    funext x
    rw [coin x]
    ring
  have R1 : (fun x => (∑ s : J → Bool, g (observe r x) (s ∘ j)) / samples J) =
      (fun x => 1 * ((∑ t, g (observe r x) t) / samples U)) := by
    funext x
    rw [coin1 x]
    have hJ : (0:ℝ) < samples J := samples_pos
    field_simp
  simp only [mean]
  rw [L1, R1, h1, h2, D.E_const]
  ring

end Reservations.Selection.System
