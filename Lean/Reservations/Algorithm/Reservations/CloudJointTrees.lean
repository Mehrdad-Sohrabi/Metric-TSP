import Reservations.CloudJointFlood

/-! # Explicit greedy trees and simultaneous forest bases

The input to a tree computation is a list of priorities, one per edge.
The simultaneous forest computation takes the chain of required
prefixes. Both can use the finite reachability test in CloudJointFlood. -/
namespace Reservations.Paths.Graphic.Scan
open TSPGap Finset RecursiveTSP RecursiveTSP.Price Search
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {n : ℕ} {β : Type*} [LinearOrder β] (k : Label n → β)
  {C : Finset (Labels n)} {F : Labels n}

def refined (e : Label n) : β ×ₗ ℕ := toLex (k e,number e)

omit [LinearOrder β] in
theorem refined_inj : Function.Injective (refined k) := by
  intro e f eq
  exact number_inj (congrArg (fun p : β ×ₗ ℕ => (ofLex p).2) eq)

def tree := select (refined k) ask (TSPGap.edgeFinset n)

theorem greedy (hn : 1 ≤ n) : Bands.Greedy k (tree k) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨h,span⟩ := selection (refined k) (F:=TSPGap.edgeFinset n) Subset.rfl
    (refined_inj k).injOn ask correct
  change Forest (tree k) (TSPGap.edgeFinset n) at h
  have reach := h.reach
  rw [edgeGraph_edgeFinset] at reach
  have connected : (edgeGraph (tree k)).Connected :=
    ⟨fun u v => by rw [reach];exact SimpleGraph.connected_top.preconnected u v⟩
  have istree : (edgeGraph (tree k)).IsTree := ⟨connected,h.acyclic⟩
  have count := istree.card_edgeFinset
  rw [edgeFinset_edgeGraph h.sub,Fintype.card_fin] at count
  refine ⟨⟨fun _ he => (mem_filter.mp (h.sub he)).2,by omega,connected⟩,?_⟩
  intro A down
  apply span
  refine ⟨down.1,?_⟩
  intro e he f hf le
  apply down.2 e he f hf
  rcases Prod.Lex.le_iff.mp le with lt|⟨eq,_⟩
  · exact le_of_lt lt
  exact le_of_eq eq

def build (C : Finset (Labels n)) (F : Labels n) := select (chainKey C number) ask F

theorem basis (hf : F ⊆ TSPGap.edgeFinset n)
    (sub : ∀ A ∈ C, A ⊆ F) (co : comparable C) :
    Forest (build C F) F ∧ ∀ A ∈ C, spans (build C F) A :=
  chain_select number hf number_inj.injOn sub co ask correct

theorem rounds (C : Finset (Labels n)) (F : Labels n) :
    (queries (chainKey C number) F).card * 2 * n = 2 * F.card * n := by
  rw [query_count,Nat.mul_comm F.card]

end Reservations.Paths.Graphic.Scan
#print axioms Reservations.Paths.Graphic.Scan.greedy
#print axioms Reservations.Paths.Graphic.Scan.basis
