import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Sum

/-! The same component allowances can be shared by all rows in a
region. Match every other row to a distinct physical label in one of
its own final contact components. -/
namespace Reservations.Manuscript.Sparse
open Classical Finset

theorem assign_with_fees {ι α : Type*} [DecidableEq α] {S : Finset ι} (v : ι → Finset α) (k : ℕ)
    (h : ∀ B ⊆ S, B.Nonempty → B.card ≤ k + (B.biUnion v).card) :
    ∃ f : S → Fin k ⊕ α, Function.Injective f ∧
      ∀ i a, f i = Sum.inr a → a ∈ v i.val := by
  let t : S → Finset (Fin k ⊕ α) := fun i => univ.disjSum (v i.val)
  have hall : ∀ A : Finset S, A.card ≤ (A.biUnion t).card := by
    intro A
    by_cases ne : A.Nonempty
    · let B := A.image Subtype.val
      have sub : B ⊆ S := by
        intro i hi
        obtain ⟨j,_,rfl⟩ := mem_image.mp hi
        exact j.property
      have eq : B.card = A.card := card_image_of_injective _ Subtype.val_injective
      have incl : (univ : Finset (Fin k)).disjSum (B.biUnion v) ⊆ A.biUnion t := by
        rintro (i | a) ha
        · obtain ⟨j,hj⟩ := ne
          exact mem_biUnion.mpr ⟨j,hj,by simp [t]⟩
        · obtain ⟨i,hi,h⟩ := mem_biUnion.mp (inr_mem_disjSum.mp ha)
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
          exact mem_biUnion.mpr ⟨j,hj,inr_mem_disjSum.mpr h⟩
      have le := card_le_card incl
      rw [card_disjSum,card_univ,Fintype.card_fin] at le
      rw [←eq]
      exact (h B sub (ne.image _)).trans le
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨f,inj,fun i a eq => ?_⟩
  have m := mem i
  rw [eq] at m
  exact inr_mem_disjSum.mp m

end Reservations.Manuscript.Sparse
