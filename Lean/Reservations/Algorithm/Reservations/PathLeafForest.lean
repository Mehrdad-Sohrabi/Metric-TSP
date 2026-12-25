import Reservations.PathAssignments

/-!
# Acyclicity and disjointness of the star assignments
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

theorem adj_of_mem (hs : S ⊆ q.F) (he : s(i,j) ∈ S) : (q.indexed S).Adj (q.U i) (q.U j) :=
  q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨he,fun h => (q.mem_F.mp (hs he)).ne (congrArg q.U h)⟩)

namespace Assignments
variable {q} (a : q.Assignments J S)
include a

theorem apart (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) : Disjoint H S := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  induction e using Sym2.ind with
  | _ i j =>
    have h := q.adj_of_mem (a.sub.trans (q.block_sub J)) he'
    have h' := q.adj_of_mem (hh.sub.trans (inter_subset_right.trans (q.block_sub J))) he
    rcases a.only _ _ h with h|h
    · exact a.free hj hh h.1 h'
    exact a.free hj hh h.1 h'.symm

theorem adjacent_must {T : Labels q.final.card} (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J)) (ht : Forest T (H ∪ S))
    (he : (q.indexed S).Adj (q.U i) (q.U j)) (hu : q.U i ∈ a.leaves) :
    s(i,j) ∈ T := by
  by_contra hn
  have hr : (edgeGraph T).Reachable i j := by
    rw [ht.reach]
    exact (q.indexed_adj.mp (q.indexed_mono subset_union_right he)).reachable
  apply (q.indexed_adj.mp he).ne
  refine propagate_reachable hr (fun k => i = k) rfl ?_
  intro b c hb hbc
  subst b
  have h' := q.indexed_adj.mpr (edgeGraph_mono ht.sub hbc)
  have hc : c = j := q.U_inj ((a.unique hj hh hu h').symm.trans (a.once hu he))
  subst c
  exact (hn (edgeGraph_adj.mp hbc).1).elim

theorem acyclic (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) :
    (edgeGraph (H ∪ S)).IsAcyclic := by
  have hs : H ∪ S ⊆ q.blockEdges J := union_subset (hh.sub.trans inter_subset_right) a.sub
  obtain ⟨T,ht,hsub⟩ := extend (hs.trans ((q.block_sub J).trans q.F_sub))
    subset_union_left hh.acyclic
  refine isAcyclic_of_subset (union_subset hsub ?_) ht.acyclic
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have h := q.adj_of_mem (a.sub.trans (q.block_sub J)) he
    rcases a.only _ _ h with h'|h'
    · exact a.adjacent_must hj hh ht h h'.1
    rw [Sym2.eq_swap]
    exact a.adjacent_must hj hh ht h.symm h'.1

theorem separate (hh : Forest H (q.heavyPool J)) :
    Disjoint (H ∪ S) (q.directEdges H J) := by
  apply Finset.disjoint_left.mpr
  intro e he hd
  induction e using Sym2.ind with
  | _ i j =>
    have hs : H ∪ S ⊆ q.F :=
      (union_subset (hh.sub.trans inter_subset_right) a.sub).trans (q.block_sub _)
    have h' : q.U i ∈ q.ordinary ∨ q.U j ∈ q.ordinary :=
      (q.indexed_union (q.adj_of_mem hs he)).elim (q.basis_touches hh) a.touches
    obtain ⟨_,_,U,hu,V,_,hv,heq⟩ := mem_filter.mp hd
    have hn := (mem_sdiff.mp (mem_filter.mp hu).2.1).2
    change s(q.U i,q.U j) = s(U,V) at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h'.elim hn hv
    exact h'.elim hv hn

theorem setting (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) :
    Setting (q.blockEdges J) H S (q.directEdges H J) :=
  ⟨(q.block_sub _).trans q.F_sub,union_subset
    (union_subset (hh.sub.trans inter_subset_right) a.sub) (q.direct_sub _ _),
    a.apart hj hh,a.separate hh,a.acyclic hj hh⟩

end Assignments
end Reservations.Bands.Region.Schedule
