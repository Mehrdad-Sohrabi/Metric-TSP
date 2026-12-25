import Reservations.RetentionProcess

/-! # Synchronous implementation of the downward retention procedure

One round recomputes every decision from the previous retained list.
A decision is final after all its strict ancestors have settled. It need
not be monotone in the list. Only comparisons on genuine cells matter. -/
namespace Reservations.Laminar
open Finset Classical

variable {n : ℕ} {α : Type*} {S : Finset (Finset (Fin n))}
  {R : RetRule n} {K : α → Finset (Finset (Fin n))} {next : α → α}

/-- Locality restricted to the given hierarchy. -/
def RetRule.Within (R : RetRule n) (S : Finset (Finset (Fin n))) : Prop :=
  ∀ (P Q : Finset (Fin n) → Prop) (D : Finset (Fin n)), D ∈ S →
    (∀ E ∈ S, D ⊂ E → (P E ↔ Q E)) → (R P D ↔ R Q D)

theorem RetRule.Within.localize (h : R.Local)
    (restricted : ∀ (P Q : Finset (Fin n) → Prop), (∀ E ∈ S, P E ↔ Q E) →
      ∀ D ∈ S, R P D ↔ R Q D) :
    R.Within S := by
  intro P Q D hD eq
  let M := fun E => if D ⊂ E then Q E else P E
  have same (E) (he : E ∈ S) : P E ↔ M E := by
    by_cases sub : D ⊂ E
    · simpa only [M,ite_eq_left sub] using eq E he sub
    simp [M,sub]
  exact (restricted P M same _ hD).trans (h M Q D (fun E l => by simp [M,l]))

theorem RetRule.Within.eligible {x : Vec n} {root : Fin n} {η : ℝ}
    (h : R.Within S) : (eligibleRule x root η R).Within S := by
  intro P Q D hD eq
  exact and_congr Iff.rfl (and_congr Iff.rfl (h P Q D hD eq))

/-- Agreement with the downward result on every cell with at most k-1
possible strict ancestors. The state may be any finite representation. -/
theorem synchronous_depth {goal : Finset (Fin n) → Prop}
    (closed : ∀ a, K (next a) ⊆ S)
    (step : ∀ a, K a ⊆ S → ∀ D ∈ S,
      (∀ E ∈ S, D ⊂ E → (E ∈ K a ↔ goal E)) → (D ∈ K (next a) ↔ goal D))
    (start : α) (base : K start ⊆ S) (k : ℕ) :
    K (next^[k] start) ⊆ S ∧
    ∀ D ∈ S, n < D.card + k → (D ∈ K (next^[k] start) ↔ goal D) := by
  induction k with
  | zero =>
    refine ⟨base,?_⟩
    intro D _ lt
    have h := card_le_univ D
    rw [Fintype.card_fin] at h
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨closed _,?_⟩
    intro D hD lt
    apply step _ ih.1 D hD
    intro E hE sub
    have := card_lt_card sub
    exact ih.2 E hE (by omega)

theorem synchronous_retention {base : Finset (Fin n) → Prop}
    (nonempty : ∀ D ∈ S, D.Nonempty)
    (localRule : R.Local) (within : R.Within S)
    (closed : ∀ a, K (next a) ⊆ S)
    (step : ∀ a, K a ⊆ S → ∀ D ∈ S,
      (D ∈ K (next a) ↔ base D ∨ R (fun E => E ∈ K a) D))
    (start : α) (valid : K start ⊆ S) (D : Finset (Fin n)) :
    D ∈ K (next^[n] start) ↔ D ∈ S ∧ retProc base R D := by
  have correct (a) (ha : K a ⊆ S) (D) (hD : D ∈ S)
      (prev : ∀ E ∈ S, D ⊂ E → (E ∈ K a ↔ retProc base R E)) :
      D ∈ K (next a) ↔ retProc base R D := by
    rw [step a ha D hD,retProc_iff localRule D]
    exact or_congr Iff.rfl (within _ _ _ hD prev)
  obtain ⟨all,settled⟩ := synchronous_depth closed correct start valid n
  constructor
  · intro h
    have mem := all h
    have pos := (nonempty D mem).card_pos
    exact ⟨mem,(settled D mem (by omega)).mp h⟩
  rintro ⟨hD,goal⟩
  have pos := (nonempty D hD).card_pos
  exact (settled D hD (by omega)).mpr goal

end Reservations.Laminar
#print axioms Reservations.Laminar.synchronous_retention
