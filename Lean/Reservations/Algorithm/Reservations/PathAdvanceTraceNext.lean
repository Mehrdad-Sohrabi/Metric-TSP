import Reservations.PathAdvanceTraceBalance

/-!
# Passing one retained edge before a pendant

An open trace from a simple claimant can continue through an
unclaimed ordinary vertex. A visible barrier at its next retained
edge would already have caused a stop.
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

namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem visible_next (uc : U ∈ M.traceSingles)
    (s : M.OpenTrace U X) (ux : U ≠ X)
    (vo : V ∈ q.ordinary) (vm : ¬q.MainContact H T J V)
    (xv : (q.indexed H).Adj X V)
    (route : (remaining (q.indexed T) (J.erase X)).Reachable U V) :
    ¬q.barrier H T J X := by
  intro bad
  have xj := (mem_sdiff.mp s.2.1).1
  have bad' : X ∉ q.ordinary ∨ q.MainContact H T J X :=
    bad.elim Or.inr fun h => Or.inl (mem_sdiff.mp h.1).2
  obtain ⟨i,j,ix,jv,adj⟩ := xv
  have label : Sym2.map q.U s(i,j) = s(X,V) := by simp [ix,jv]
  apply (mem_sdiff.mp uc).2
  refine mem_filter.mpr ⟨M.trace_sub uc,s(i,j),mem_biUnion.mpr ⟨X,xj,?_⟩,X,V,s,ux,
    bad',vo,vm,route,label⟩
  unfold Schedule.barrier at bad
  rw [referralsAt,ite_eq_left bad]
  exact mem_filter.mpr ⟨(edgeGraph_adj.mp adj).1,by rw [label];simp⟩

theorem open_next (s : M.OpenTrace U V)
    (vo : V ∈ q.ordinary) (vm : ¬q.MainContact H T J V)
    (vc : V ≠ U → V ∉ M.claimants) (vx : (q.indexed H).Adj V X) :
    M.OpenTrace U X := by
  have xj := (mem_usable.mp (q.basis_core M.path.rel.1 M.path.base vx)).1
  have vj := (mem_sdiff.mp s.2.1).1
  refine ⟨s.1,mem_sdiff.mpr ⟨xj,fun i => q.isolate_no_heavy M.path.rel.1 M.path.base i vx.symm⟩,?_⟩
  intro Y y
  by_cases eq : Y = V
  · subst Y
    exact ⟨vo,vm,vc y.2.1⟩
  apply s.2.2 Y
  refine ⟨y.1,y.2.1,eq,fun r => y.2.2.2 (r.trans ?_)⟩
  exact Adj.reachable (show (remaining (q.indexed T) (J.erase Y)).Adj V X from
    ⟨q.indexed_mono M.path.keeps vx,mem_erase.mpr ⟨Ne.symm eq,vj⟩,
      mem_erase.mpr ⟨y.2.2.1.symm,xj⟩⟩)

theorem open_origin (uc : U ∈ M.claimants) : M.OpenTrace U U :=
  ⟨uc,M.claimant_away uc,fun _ h => (h.2.2.2 (.refl _)).elim⟩

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.visible_next
