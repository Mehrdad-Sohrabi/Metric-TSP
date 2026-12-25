import RecursiveTSP.Usable

/-! Vertex blocks, including bridge blocks of size two, of a residual graph. -/
noncomputable section
namespace RecursiveTSP.Price.Exposure
open Finset Classical

structure Decomposition {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A : Finset V) where
  blocks : Finset (Finset V)
  sub : ∀ J ∈ blocks, J ⊆ A
  cases : ∀ J ∈ blocks, (J.card = 2 ∧ connectedOn G J) ∨ Biconnected G J
  rank : (∑ J ∈ blocks, (J.card - 1)) + (clusters G A).card = A.card
  meet : ∀ J ∈ blocks, ∀ K ∈ blocks, J ≠ K → (J ∩ K).card ≤ 1
  cover : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → ∃ J ∈ blocks, u ∈ J ∧ v ∈ J
  absorb : ∀ J ∈ blocks, ∀ u ∈ J, connectedOn G ((cluster G A u).erase u) →
    ∀ v ∈ A, G.Adj u v → v ∈ J
  bridge : ∀ J ∈ blocks, J.card = 2 → ∀ u ∈ J, ∀ v ∈ J, G.Adj u v →
    ¬ ((remaining G A).deleteEdges {s(u,v)}).Reachable u v

end RecursiveTSP.Price.Exposure
