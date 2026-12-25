import Reservations.PathAdvanceTraceInside

/-!
# Both orientations of a missed link can be traced

A trace only needs control of nonisolated neighbors in the branch
towards the tip. In the reverse orientation this control is a
consequence of the prohibition on a chord crossing the owner.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

structure TraceDirection (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (U X : Piece n) : Prop where
  b : q.BranchForest H T J
  owner : U ∈ J ∩ q.ordinary
  main : ¬ q.MainContact H T J U
  full : Residual.FullAt R.graph (q.indexed H) J U
  adj : (q.indexed H).Adj U X
  outward : ∀ Z ∈ q.neighbors U, Z ≠ X →
    (remaining (q.indexed T) (J.erase U)).Reachable X Z → Z ∈ q.isolates J

namespace BranchArrow
variable (a : q.BranchArrow H T J e U X) (ok : q.branchEligible H T J U X)
include a ok

theorem forward_trace : q.TraceDirection H T J U X := by
  have full := candidate_full a.b.rel.1 a.b.base a.b.tree a.b.keeps a.owner a.edge
    a.labelEq a.adj (ok.2.imp_right And.left)
  refine ⟨a.b,a.owner,ok.1,full,a.adj,?_⟩
  intro Z hz zx r
  have zj := q.witness_neighbors (mem_filter.mp a.b.rel.1).1
    (mem_inter.mp a.owner).1 (mem_inter.mp a.owner).2 hz
  exact q.pendantSet_sub (a.in_branch ok hz zx (mem_cluster.mpr
    ⟨mem_erase.mpr ⟨(q.neighbors_mem hz).2.ne.symm,zj⟩,r⟩))

theorem backward_trace (xo : X ∈ q.ordinary) (main : ¬ q.MainContact H T J X) :
    q.TraceDirection H T J X U := by
  have xj := (mem_usable.mp a.usable_link).1
  have own := mem_inter.mpr ⟨xj,xo⟩
  have full := candidate_full a.b.rel.1 a.b.base a.b.tree a.b.keeps own a.edge
    (a.labelEq.trans Sym2.eq_swap) a.adj.symm (.inl (mem_inter.mp a.owner).2)
  refine ⟨a.b,own,main,full,a.adj.symm,?_⟩
  intro Z hz zu r
  have zj := q.witness_neighbors (mem_filter.mp a.b.rel.1).1 xj xo hz
  exact q.pendantSet_sub (a.reverse_branch ok zj zu (q.neighbors_mem hz).2 r)

end BranchArrow

namespace TraceDirection
variable (a : q.TraceDirection H T J U X)
include a

theorem usable_link : X ∈ usable R.graph J U := q.basis_core a.b.rel.1 a.b.base a.adj
theorem opposite (v : Interior R.graph (q.indexed H) J U X Y)
    (hz : Z ∈ q.neighbors U) (zx : Z ≠ X) (ni : Z ∉ q.isolates J) :
    (remaining (q.indexed T) (J.erase U)).Reachable Y Z := by
  have uj := (mem_inter.mp a.owner).1
  have hb := (mem_filter.mp a.b.rel.1).1
  have zj := q.witness_neighbors hb uj (mem_inter.mp a.owner).2 hz
  have z := mem_erase.mpr ⟨(q.neighbors_mem hz).2.ne.symm,zj⟩
  obtain ⟨K,hk,uk,r⟩ := neighbor_of_reachable (q.indexed T) J z
    (q.block_spanning hb a.b.tree Z zj U uj)
  by_cases h : (q.indexed H).Adj U K
  · rcases v.limited K (mem_erase.mp hk).2 h with rfl|rfl
    · exact (ni (a.outward _ hz zx r.symm)).elim
    exact r.symm
  exact (ni (q.pendantSet_sub (a.b.extra_branch a.owner a.main uk h r.symm))).elim

end TraceDirection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchArrow.backward_trace
#print axioms Reservations.Bands.Region.Schedule.TraceDirection.opposite
