import Reservations.DonorLaw

/-!
# Joint laws of several panels under fresh pivots

The manuscript's "fresh pivot" arguments (e.g. Draft 7615–7616: "the lower donor is unrestricted by
fresh pivots at `m,i`") say that the bits of a donor's panel are independent of the bits that
define the owner's event. Here:

* `fresh_left`, `fresh_right`: a fresh family restricts to fresh subfamilies;
* `mean_mul_sum`: for a fresh family `Sum.elim r₁ r₂` and distinct coin owners, a function of the
  first part times a function of the second has mean equal to the product of the means
  (independence, from `local_table`);
* `fresh_sum3`: three rows with successive private tops above a fresh family extend it
  (the triangular "fresh pivot" step, as `adjoin_fresh` for one row).
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits
open scoped Classical
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

theorem fresh_left {R₁ R₂ : Type} [Fintype R₁] [Fintype R₂] {r₁ : R₁ → A} {r₂ : R₂ → A}
    (h : D.Fresh (Sum.elim r₁ r₂)) : D.Fresh r₁ := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • r₁ i) = 0 at hu
    have hz : combination (Sum.elim r₁ r₂) (Sum.elim u 0) = 0 := by
      change (∑ i, Sum.elim u 0 i • Sum.elim r₁ r₂ i) = 0
      rw [Fintype.sum_sum_type]
      simpa using hu
    have := h.inj (hz.trans (map_zero _).symm)
    funext i
    exact congrFun this (Sum.inl i)
  · intro i
    exact h.bounded (Sum.inl i)

theorem fresh_right {R₁ R₂ : Type} [Fintype R₁] [Fintype R₂] {r₁ : R₁ → A} {r₂ : R₂ → A}
    (h : D.Fresh (Sum.elim r₁ r₂)) : D.Fresh r₂ := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • r₂ i) = 0 at hu
    have hz : combination (Sum.elim r₁ r₂) (Sum.elim (0 : R₁ → F) u) = 0 := by
      change (∑ i, Sum.elim (0 : R₁ → F) u i • Sum.elim r₁ r₂ i) = 0
      rw [Fintype.sum_sum_type]
      simpa using hu
    have := h.inj (hz.trans (map_zero _).symm)
    funext i
    exact congrFun this (Sum.inr i)
  · intro i
    exact h.bounded (Sum.inr i)

variable [Fintype J]

/-- Independence of two parts of a fresh family with disjoint coin owners. -/
theorem mean_mul_sum (complete : D.Coordinates) {R₁ R₂ U₁ U₂ : Type} [Fintype R₁] [Fintype R₂]
    [Fintype U₁] [Fintype U₂] {r₁ : R₁ → A} {r₂ : R₂ → A} (fresh : D.Fresh (Sum.elim r₁ r₂))
    {j₁ : U₁ → J} {j₂ : U₂ → J} (hj : Function.Injective (Sum.elim j₁ j₂))
    (f : (R₁ → F) → (U₁ → Bool) → ℝ) (g : (R₂ → F) → (U₂ → Bool) → ℝ) :
    D.mean (fun x s => f (observe r₁ x) (s ∘ j₁) * g (observe r₂ x) (s ∘ j₂)) =
      D.mean (fun x s => f (observe r₁ x) (s ∘ j₁)) *
        D.mean (fun x s => g (observe r₂ x) (s ∘ j₂)) := by
  have h1 := D.local_table complete (D.fresh_left fresh) j₁ (hj.comp Sum.inl_injective) f
  have h2 := D.local_table complete (D.fresh_right fresh) j₂ (hj.comp Sum.inr_injective) g
  let G : (R₁ ⊕ R₂ → F) → (U₁ ⊕ U₂ → Bool) → ℝ :=
    fun w t => f (w ∘ Sum.inl) (t ∘ Sum.inl) * g (w ∘ Sum.inr) (t ∘ Sum.inr)
  have h3 := D.local_table complete fresh (Sum.elim j₁ j₂) hj G
  have e : (fun x s => f (observe r₁ x) (s ∘ j₁) * g (observe r₂ x) (s ∘ j₂)) =
      (fun x s => G (observe (Sum.elim r₁ r₂) x) (s ∘ Sum.elim j₁ j₂)) := rfl
  rw [e, h1, h2, h3]
  have hs : (∑ w : R₁ ⊕ R₂ → F, ∑ t : U₁ ⊕ U₂ → Bool, G w t) =
      (∑ w, ∑ t, f w t) * (∑ w, ∑ t, g w t) := by
    rw [← (Equiv.sumArrowEquivProdArrow R₁ R₂ F).symm.sum_comp]
    have inner (p : (R₁ → F) × (R₂ → F)) :
        (∑ t : U₁ ⊕ U₂ → Bool, G ((Equiv.sumArrowEquivProdArrow R₁ R₂ F).symm p) t) =
          (∑ t, f p.1 t) * (∑ t, g p.2 t) := by
      rw [← (Equiv.sumArrowEquivProdArrow U₁ U₂ Bool).symm.sum_comp, Fintype.sum_prod_type,
        Finset.sum_mul_sum]
      rfl
    simp only [inner]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hc : (Fintype.card (R₁ ⊕ R₂ → F) : ℝ) =
      (Fintype.card (R₁ → F) : ℝ) * (Fintype.card (R₂ → F) : ℝ) := by
    simp [Fintype.card_sum, pow_add]
  have hu : samples (U₁ ⊕ U₂) = samples U₁ * samples U₂ := by
    simp [samples, Fintype.card_sum, pow_add]
  have hden : (Fintype.card (R₁ ⊕ R₂ → F) : ℝ) * samples (U₁ ⊕ U₂) =
      ((Fintype.card (R₁ → F) : ℝ) * samples U₁) * ((Fintype.card (R₂ → F) : ℝ) * samples U₂) := by
    rw [hc, hu]
    ring
  rw [div_mul_div_comm]
  convert congrArg₂ (· / ·) hs hden using 2
  all_goals (congr! 3)

/-- Three rows with successive private tops above a fresh family extend it. -/
theorem fresh_sum3 {R₁ : Type} [Fintype R₁] {r₁ : R₁ → A} (h : D.Fresh r₁) {a₀ a₁ a₂ : A}
    {k₀ k₁ k₂ : ℕ} (t₀ : D.Top k₀ a₀) (t₁ : D.Top k₁ a₁) (t₂ : D.Top k₂ a₂)
    (n₀ : k₀ < D.n) (n₁ : k₁ < D.n) (n₂ : k₂ < D.n)
    (b₀ : ∀ i, D.Below k₀ (r₁ i)) (b₁ : ∀ i, D.Below k₁ (r₁ i)) (b₂ : ∀ i, D.Below k₂ (r₁ i))
    (b₁₀ : D.Below k₁ a₀) (b₂₀ : D.Below k₂ a₀) (b₂₁ : D.Below k₂ a₁) :
    D.Fresh (Sum.elim r₁ ![a₀, a₁, a₂]) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • Sum.elim r₁ ![a₀, a₁, a₂] i) = 0 at hu
    rw [Fintype.sum_sum_type, Fin.sum_univ_three] at hu
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hu
    have e2 := congrArg (D.test k₂) hu
    simp [map_sum, map_smul, map_add, t₂.2, b₂₀ _ le_rfl, b₂₁ _ le_rfl,
      fun i => b₂ i _ le_rfl] at e2
    rw [e2, zero_smul, add_zero] at hu
    have e1 := congrArg (D.test k₁) hu
    simp [map_sum, map_smul, map_add, t₁.2, b₁₀ _ le_rfl, fun i => b₁ i _ le_rfl] at e1
    rw [e1, zero_smul, add_zero] at hu
    have e0 := congrArg (D.test k₀) hu
    simp [map_sum, map_smul, map_add, t₀.2, fun i => b₀ i _ le_rfl] at e0
    rw [e0, zero_smul, add_zero] at hu
    have hl : (fun i => u (Sum.inl i)) = 0 := h.inj (hu.trans (map_zero _).symm)
    funext i
    rcases i with i | i
    · exact congrFun hl i
    · fin_cases i
      · exact e0
      · exact e1
      · exact e2
  · rintro (i | i)
    · exact h.bounded i
    · have below (k : ℕ) (a : A) (t : D.Top k a) (lt : k < D.n) : D.Below D.n a :=
        fun m hm => t.1 m (by omega)
      fin_cases i
      · exact below _ _ t₀ n₀
      · exact below _ _ t₁ n₁
      · exact below _ _ t₂ n₂

end Reservations.Selection.System
