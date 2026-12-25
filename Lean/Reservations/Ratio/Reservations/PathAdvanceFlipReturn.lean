import Reservations.PathAdvanceFlipOpen

/-!
# Routes from the ordinary tip of a missed link

If the tip also claims a missed link, the two directions prohibit
all non-isolate neighbors except the two immediate retained neighbors.
Otherwise prefix the reverse route by the originally claimed edge.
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

theorem TraceDirection.same_side (a : q.TraceDirection H T J X U)
    (b : q.TraceDirection H T J X V) (hz : Z ∈ q.neighbors X)
    (zu : Z ≠ U) (zv : Z ≠ V) (zi : Z ∉ q.isolates J) : U = V := by
  obtain ⟨Y,pair,_⟩ := a.b.other a.full a.adj
  have r := a.opposite pair hz zu zi
  rcases pair.limited V (mem_usable.mp b.usable_link).1 b.adj with eq|eq
  · exact eq.symm
  subst Y
  exact (zi (b.outward Z hz zv r)).elim

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)

theorem reverse (hu : U ∈ A.reversals) : q.TraceDirection H T J (A.peer U) U := by
  obtain ⟨us,xo,_⟩ := mem_filter.mp hu
  exact (A.picked us).backward_trace (A.good U us) xo (fun h => A.tip_clear us (.inl h))

theorem return_path (hu : U ∈ A.reversals) (hz : Z ∈ q.neighbors (A.peer U))
    (zu : Z ≠ U) (zi : Z ∉ q.isolates J) :
    StrictlyBetween (q.indexed T) J U Z (A.peer U) := by
  have a := A.reverse hu
  exact ⟨(mem_inter.mp a.owner).1,a.adj.ne,(q.neighbors_mem hz).2.ne,
    fun r => zi (a.outward Z hz zu r)⟩

theorem return_open (hu : U ∈ A.reversals) (hz : Z ∈ q.neighbors (A.peer U))
    (zu : Z ≠ U) (zi : Z ∉ q.isolates J) :
    ¬q.barrier H T J Z ∧ ∀ V, StrictlyBetween (q.indexed T) J (A.peer U) Z V →
      M.OpenTrace U V ∧ U ≠ V ∧ ¬q.barrier H T J V ∧ A.peer U ∉ M.claimants ∧
        V ∈ q.ordinary ∧ V ∉ M.claimants := by
  obtain ⟨us,xo,unseen⟩ := mem_filter.mp hu
  have a := A.reverse hu
  have xj := (mem_inter.mp a.owner).1
  have zj := q.witness_neighbors (mem_filter.mp M.path.rel.1).1 xj xo hz
  have off := mem_sdiff.mpr ⟨zj,zi⟩
  have xz := (q.neighbors_mem hz).2
  by_cases claim : A.peer U ∈ M.claimants
  · have away : A.peer U ∉ M.boundaryStops := fun h => unseen (M.boundary_visible h)
    refine ⟨M.boundary_clear claim away off xz,?_⟩
    intro V v
    obtain ⟨_,f,hf,ok⟩ := mem_filter.mp claim
    have b := (M.assigned hf).forward_trace ok
    have eq : Z = M.tip f := by
      by_contra ne
      exact A.opposite_tip us hf (a.same_side b hz zu ne zi).symm
    have h : (q.indexed T).Adj (A.peer U) (M.tip f) := q.indexed_mono M.path.keeps b.adj
    rw [← eq] at h
    exact (v.2.2.2 (Adj.reachable (show (remaining (q.indexed T) (J.erase V)).Adj
      (A.peer U) Z from ⟨h,mem_erase.mpr ⟨v.2.1.symm,xj⟩,
        mem_erase.mpr ⟨v.2.2.1.symm,zj⟩⟩))).elim
  have x := A.return_path hu hz zu zi
  have uj := (mem_inter.mp (A.picked us).owner).1
  have vacant (V) (v : StrictlyBetween (q.indexed T) J U Z V) : V ∉ M.claimants := by
    by_cases eq : V = A.peer U
    · exact eq ▸ claim
    have ux : (remaining (q.indexed T) (J.erase V)).Adj U (A.peer U) :=
      ⟨q.indexed_mono M.path.keeps a.adj.symm,mem_erase.mpr ⟨v.2.1.symm,uj⟩,
        mem_erase.mpr ⟨Ne.symm eq,xj⟩⟩
    exact M.no_interior (A.peer_away us) off xz
      ⟨v.1,eq,v.2.2.1,fun r => v.2.2.2 (ux.reachable.trans r)⟩
  obtain ⟨s,bar⟩ := M.open_route us off zu.symm vacant
  refine ⟨bar,fun V v => ?_⟩
  have v' := (x.flip.before M.path.tree_connected zj v.flip).flip
  obtain ⟨vo,vm,vc⟩ := s.2.2 V v'
  exact ⟨s.shorten v',v'.2.1.symm,
    fun h => h.elim vm (fun b => (mem_sdiff.mp b.1).2 vo),claim,vo,vc⟩

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.return_open
