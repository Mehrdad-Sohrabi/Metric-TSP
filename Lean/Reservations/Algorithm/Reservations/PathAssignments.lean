import Reservations.PathKept

/-!
# Star assignments at unmarked isolates
Each participating isolate has at most one assigned adjacency. Its
other end is ordinary. The heavy forest cannot meet such a leaf, so
the assignments give a star forest after heavy contraction.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H S : Labels q.final.card} {J : Finset (Piece n)}
  {U V : Piece n} {i j : Fin q.final.card}

theorem basis_core (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (he : (q.indexed H).Adj U V) : V ∈ usable R.graph J U := by
  obtain ⟨hu,hv⟩ := q.indexed_local (hh.sub.trans inter_subset_right) he
  obtain ⟨i,j,rfl,rfl,he⟩ := he
  have h := (mem_inter.mp (hh.sub (edgeGraph_adj.mp he).1)).1
  obtain ⟨_,u,v,h',ho,K,hK,hb,hu',hv'⟩ := mem_filter.mp h
  have hc := (mem_filter.mp ho).1
  have hk : K ∈ q.cyclic := mem_filter.mpr ⟨hK,hb⟩
  rcases Sym2.eq_iff.mp h' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · subst u v
    rw [q.only_block (mem_filter.mp hj).1 hk hu hu' hc]
    exact hv'
  subst u v
  rw [q.only_block (mem_filter.mp hj).1 hk hv hu' hc]
  exact usable_symm hu' hv'

structure Assignments (J : Finset (Piece n)) (S : Labels q.final.card) where
  leaves : Finset (Piece n)
  owner : Piece n → Piece n
  sub : S ⊆ q.blockEdges J
  terminal : ∀ U ∈ leaves, U ∈ q.terminals J
  unmarked : ∀ U ∈ leaves, U ∉ q.marked J
  isolated : ∀ U ∈ leaves, q.isolate J U
  host : ∀ U ∈ leaves, owner U ∈ q.ordinary
  only : ∀ U V, (q.indexed S).Adj U V →
    U ∈ leaves ∧ owner U = V ∨ V ∈ leaves ∧ owner V = U

namespace Assignments
variable {q} (a : q.Assignments J S)

theorem not_ordinary (hu : U ∈ a.leaves) : U ∉ q.ordinary :=
  (mem_sdiff.mp (a.terminal _ hu)).2

theorem uncounted (hu : U ∈ a.leaves) (t : ℝ) : U ∈ q.uncounted J t :=
  mem_sdiff.mpr ⟨a.terminal _ hu,fun h => a.unmarked _ hu (mem_filter.mp h).1⟩

include a in
theorem touches (he : (q.indexed S).Adj U V) : U ∈ q.ordinary ∨ V ∈ q.ordinary := by
  rcases a.only _ _ he with ⟨hu,rfl⟩|⟨hv,rfl⟩
  · exact .inr (a.host _ hu)
  exact .inl (a.host _ hv)

theorem free (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hu : U ∈ a.leaves) : ¬(q.indexed H).Adj U V := by
  intro he
  have hv := (q.basis_touches hh he).resolve_left (a.not_ordinary hu)
  exact disjoint_left.mp (a.isolated _ hu) (q.basis_core hj hh he) hv

theorem once (hu : U ∈ a.leaves) (he : (q.indexed S).Adj U V) : a.owner U = V := by
  rcases a.only _ _ he with h|⟨hv,rfl⟩
  · exact h.2
  exact (a.not_ordinary hu (a.host _ hv)).elim

theorem unique (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hu : U ∈ a.leaves) (he : (q.indexed (H ∪ S)).Adj U V) : a.owner U = V :=
  a.once hu ((q.indexed_union he).resolve_left (a.free hj hh hu))

end Assignments
end Reservations.Bands.Region.Schedule
