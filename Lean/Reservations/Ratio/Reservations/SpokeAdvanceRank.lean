import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A shared path may serve several contacts. Count edges by forest rank
instead of selecting a separate path for each contact. -/
noncomputable section
namespace Reservations.Spokes
open SimpleGraph Finset Classical

theorem rank_of_paths {V : Type} [Finite V] {F G : SimpleGraph V} (acyclic : F.IsAcyclic)
    (spans : ∀ u v, F.Adj u v → G.Reachable u v) :
    F.edgeSet.ncard ≤ G.edgeSet.ncard := by
  obtain ⟨T,sub,tree,eq⟩ := G.exists_isAcyclic_reachable_eq_le
  have reach : ∀ u v, F.Reachable u v → T.Reachable u v := by
    rw [eq]
    rintro u v ⟨p⟩
    induction p with
    | nil => exact .rfl
    | cons e _ ih => exact (spans _ _ e).trans ih
  let project : F.ConnectedComponent → T.ConnectedComponent :=
    Quot.lift T.connectedComponentMk (fun u v p => ConnectedComponent.sound (reach u v p))
  have onto : Function.Surjective project := by
    intro C
    obtain ⟨u,rfl⟩ := C.exists_rep
    exact ⟨F.connectedComponentMk u,rfl⟩
  have bound := Nat.card_le_card_of_surjective project onto
  have a := acyclic.ncard_edgeSet_add_card_connectedComponent
  have b := tree.ncard_edgeSet_add_card_connectedComponent
  exact le_trans (show F.edgeSet.ncard ≤ T.edgeSet.ncard by omega)
    (Set.ncard_mono (edgeSet_mono sub))

end Reservations.Spokes
#print axioms Reservations.Spokes.rank_of_paths
