import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Two edge splits on three marked children

In §8 of *Reservations and parity correction for metric TSP*, the case of three
large remaining children requires two cuts of the original child tree.
A split isolates one of the three when the other two stay on its other side.
The two isolated children can always be chosen distinctly. We only use
connectivity to find edges. In the application acyclicity ensures the sides
are disjoint.
-/

namespace Reservations.Laminar.HeadTripod
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A first edge on a route from v to u, followed by a route avoiding that edge. -/
theorem first_edge {v u : V} (h : G.Reachable v u) (hne : v ≠ u) :
    ∃ w, G.Adj v w ∧ (G.deleteEdges {s(v,w)}).Reachable w u := by
  have path := (reachable_iff_reflTransGen v u).mp h
  clear h
  induction path with
  | refl => exact (hne rfl).elim
  | @tail j k _ ha ih =>
    by_cases hv : v = j
    · subst j
      exact ⟨k,ha,.refl _⟩
    obtain ⟨w,hw,hr⟩ := ih hv
    have step : (G.deleteEdges {s(v,w)}).Adj j k := by
      refine deleteEdges_adj.mpr ⟨ha,fun hm => ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with h | h
      · exact hv h.1.symm
      · exact hne h.2.symm
    exact ⟨w,hw,hr.trans step.reachable⟩

/-- Removing an edge of a connected graph leaves each vertex accessible
from one endpoint. -/
theorem sides {i j k : V} (h : G.Reachable i k) :
    (G.deleteEdges {s(i,j)}).Reachable i k ∨ (G.deleteEdges {s(i,j)}).Reachable j k := by
  have path := (reachable_iff_reflTransGen i k).mp h
  clear h
  induction path with
  | refl => exact .inl (.refl _)
  | @tail u v _ ha ih =>
    by_cases he : s(u,v) = s(i,j)
    · rcases Sym2.eq_iff.mp he with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact .inr (.refl _)
      · exact .inl (.refl _)
    have step : (G.deleteEdges {s(i,j)}).Adj u v :=
      deleteEdges_adj.mpr ⟨ha,fun hm => he (Set.mem_singleton_iff.mp hm)⟩
    exact ih.imp (fun p => p.trans step.reachable) (fun p => p.trans step.reachable)

/-- There is an edge of the child tree with v on one side and u and w on the other. -/
def Isolates (G : SimpleGraph V) (v u w : V) : Prop :=
  ∃ a b, G.Adj a b ∧ (G.deleteEdges {s(a,b)}).Reachable a v ∧
    (G.deleteEdges {s(a,b)}).Reachable b u ∧ (G.deleteEdges {s(a,b)}).Reachable b w

theorem Isolates.swap {v u w : V} (h : Isolates G v u w) : Isolates G v w u := by
  obtain ⟨a,b,e,r,p,q⟩ := h
  exact ⟨a,b,e,r,q,p⟩

theorem one_end (hc : G.Preconnected) {v u : V} (hne : v ≠ u) (w : V) :
    Isolates G v u w ∨ Isolates G u v w := by
  obtain ⟨j,hadj,hj⟩ := first_edge (hc v u) hne
  rcases sides (j := j) (hc v w) with h | h
  · right
    refine ⟨j,v,hadj.symm,?_⟩
    rw [Sym2.eq_swap]
    exact ⟨hj,.refl _,h⟩
  · exact .inl ⟨v,j,hadj,.refl _,hj,h⟩

/-- **Two leaf splits in the span of a triple.** The order of the
selected large children can change. -/
theorem two_ends (hc : G.Preconnected) {p : V → Prop} {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : p i) (hj : p j) (hk : p k) :
    ∃ v u w, v ≠ u ∧ v ≠ w ∧ u ≠ w ∧ p v ∧ p u ∧ p w ∧
      Isolates G v u w ∧ Isolates G u v w := by
  rcases one_end hc hij k with h1|h1
  · rcases one_end hc hjk i with h2|h2
    · exact ⟨i,j,k,hij,hik,hjk,hi,hj,hk,h1,h2.swap⟩
    · exact ⟨i,k,j,hik,hij,hjk.symm,hi,hk,hj,h1.swap,h2.swap⟩
  · rcases one_end hc hik j with h2|h2
    · exact ⟨i,j,k,hij,hik,hjk,hi,hj,hk,h2.swap,h1⟩
    · exact ⟨j,k,i,hjk,hij.symm,hik.symm,hj,hk,hi,h1.swap,h2.swap⟩

end Reservations.Laminar.HeadTripod
