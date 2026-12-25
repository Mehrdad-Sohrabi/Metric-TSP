import Reservations.SwitchPrice

/-!
# Ordinary parities and spoke switches in one merged order

`SwitchPrice.choose` fixes all ordinary pair parities first and then the spoke
switches, so `Switches.ordinary` asks that no switch spoke crosses any ordinary
test shore. In the actual schedule the ordinary removals are processed from lower
to higher prices, and a removed child of a lower region may lie inside the
contact child or the large member of a spoke. A spoke label from such a child
can then cross a lower-level test shore, so `Switches.ordinary` can fail for the
spokes of §11. The draft decides the lower parities afterwards (internal trees and
reservations at pieces are chosen afterwards, lines 4280–4283).

`choose_merged` is the parity choice for one merged order of the two lists: it
only needs that the links of each decision avoid the test shores of all later
decisions, as in `choose_pairs`. Placing the switches of each level after the
ordinary removals of lower levels and before those of the same and higher
levels, this holds when (i) the links of lower regions lie inside or outside each
contact child, (ii) a spoke avoids the shores of the unrepresented removals of
its own and higher regions.
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing
variable {n m k : ℕ}

/-- Splitting the copies of a merged family along the merge. -/
theorem copies_merge {α : Type*} (σ : Fin (m + k) ≃ Fin m ⊕ Fin k) (f : Fin (m + k) → α) :
    (univ : Finset (Fin (m + k))).val.map f =
      (univ : Finset (Fin m)).val.map (fun i => f (σ.symm (.inl i))) +
        (univ : Finset (Fin k)).val.map (fun j => f (σ.symm (.inr j))) := by
  have hu : (univ : Finset (Fin (m + k))) = univ.map σ.symm.toEmbedding :=
    (Finset.map_univ_equiv σ.symm).symm
  rw [hu,Finset.map_val,Multiset.map_map,← Finset.univ_disjSum_univ]
  change Multiset.map (f ∘ σ.symm) ((univ : Finset (Fin m)).val.map Sum.inl +
    (univ : Finset (Fin k)).val.map Sum.inr) = _
  rw [Multiset.map_add,Multiset.map_map,Multiset.map_map]
  rfl

/-- Odd tests for ordinary removals and spoke switches decided in one merged order:
each decision's two links avoid the test shores of all later decisions. -/
theorem choose_merged (G : Edges n) (a b : Fin m → Label n) (U : Fin m → Finset (Fin n))
    (near far : Fin k → Label n) (EU : Fin k → Finset (Fin n))
    (σ : Fin (m + k) ≃ Fin m ⊕ Fin k)
    (h₁ : ∀ t, Sum.elim a near (σ t) ∈ cutEdges (Sum.elim U EU (σ t)))
    (h₂ : ∀ t, Sum.elim b far (σ t) ∉ cutEdges (Sum.elim U EU (σ t)))
    (h₃ : ∀ t t', t < t' → Sum.elim a near (σ t) ∉ cutEdges (Sum.elim U EU (σ t')) ∧
      Sum.elim b far (σ t) ∉ cutEdges (Sum.elim U EU (σ t'))) :
    ∃ K R : Fin m → Label n, ∃ F : Fin k → Label n,
      (∀ i, (K i = a i ∧ R i = b i) ∨ (K i = b i ∧ R i = a i)) ∧
      (∀ j, F j = near j ∨ F j = far j) ∧
      (∀ i, Odd (crossings (U i) (G + copies univ K + copies univ F))) ∧
      (∀ j, Odd (crossings (EU j) (G + copies univ K + copies univ F))) := by
  obtain ⟨K',R',hs,ho⟩ := choose_pairs G (fun t => Sum.elim a near (σ t))
    (fun t => Sum.elim b far (σ t)) (fun t => Sum.elim U EU (σ t)) h₁ h₂ h₃ univ
  let K := fun i => K' (σ.symm (.inl i))
  let R := fun i => R' (σ.symm (.inl i))
  let F := fun j => K' (σ.symm (.inr j))
  have split : copies univ K' = copies univ K + copies univ F := copies_merge σ K'
  have hG : G + copies univ K' = G + copies univ K + copies univ F := by
    rw [split,add_assoc]
  refine ⟨K,R,F,?_,?_,?_,?_⟩
  · intro i
    have := hs (σ.symm (.inl i)) (mem_univ _)
    simpa only [Equiv.apply_symm_apply,Sum.elim_inl] using this
  · intro j
    have := hs (σ.symm (.inr j)) (mem_univ _)
    simp only [Equiv.apply_symm_apply,Sum.elim_inr] at this
    exact this.imp And.left And.left
  · intro i
    have := ho (σ.symm (.inl i)) (mem_univ _)
    simp only [Equiv.apply_symm_apply,Sum.elim_inl] at this
    rwa [hG] at this
  · intro j
    have := ho (σ.symm (.inr j)) (mem_univ _)
    simp only [Equiv.apply_symm_apply,Sum.elim_inr] at this
    rwa [hG] at this

end Reservations.Incidence.Plan
