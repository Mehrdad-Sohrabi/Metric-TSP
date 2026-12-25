import Reservations.PathAdvanceTraceApproach

/-!
# An interval whose entire interior admits open traces

At a vertex strictly between a claimant and its unobstructed far tip,
the prefix of the trace is itself open. All interior losses are free.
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

theorem open_interval (he : e ∈ M.fiber U) (ok : q.branchEligible H T J U (M.tip e))
    (free : U ∉ M.boundaryStops) :
    ∃ Z I, q.TwinSegment J U (M.tip e) Z I ∧ M.tip e ∉ I ∧ I ⊆ M.free ∧
      ¬q.barrier H T J Z ∧ ∀ V ∈ I, M.OpenTrace U V ∧ U ≠ V ∧ ¬q.barrier H T J V := by
  have a := M.assigned he
  have uc : U ∈ M.claimants := mem_filter.mpr
    ⟨mem_filter.mpr ⟨a.owner,e,he⟩,e,he,ok⟩
  have clean : ¬q.traceObstruction H T J U (M.tip e) := by
    rintro ⟨Z,hz,_,zi,V,v,bad⟩
    have zj := q.witness_neighbors (mem_filter.mp M.path.rel.1).1
      (mem_inter.mp a.owner).1 (mem_inter.mp a.owner).2 hz
    exact free (mem_union_left _ (mem_filter.mpr ⟨uc,Z,mem_sdiff.mpr ⟨zj,zi⟩,(q.neighbors_mem hz).2,V,v,bad⟩))
  obtain ⟨Z,I,s,xn,inside⟩ := (a.forward_trace ok).segment clean
  have hz := mem_sdiff.mpr ⟨s.tip,s.apart⟩
  have uz := (q.neighbors_mem s.supported).2
  have op := M.open_neighbor uc free hz uz
  have each (V) (hv : V ∈ I) : M.OpenTrace U V ∧ U ≠ V ∧ ¬q.barrier H T J V := by
    have v := (inside V hv).1
    refine ⟨op.shorten v,v.2.1.symm,?_⟩
    exact fun bad => bad.elim (inside V hv).2 (fun h => (mem_sdiff.mp h.1).2 (op.2.2 V v).1)
  refine ⟨Z,I,s,xn,?_,M.boundary_clear uc free hz uz,each⟩
  intro V hv
  refine mem_sdiff.mpr ⟨s.inside hv,?_⟩
  intro owner
  obtain ⟨f,hf⟩ := (mem_filter.mp owner).2
  have a := M.assigned hf
  apply (op.2.2 V (inside V hv).1).2.2
  refine mem_filter.mpr ⟨owner,f,hf,(inside V hv).2,?_⟩
  have near := q.usable_neighbors (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1) _ a.usable_link
  rcases mem_insert.mp (s.closed V hv near) with eq|h
  · exact .inl (eq.symm ▸ (M.clean_claim uc).1)
  rcases mem_insert.mp h with eq|h
  · by_cases o : M.tip f ∈ q.ordinary
    · exact .inl o
    exact .inr (M.tip_leaf uc free (Z:=M.tip f) (eq.symm ▸ hz) (eq.symm ▸ uz) a.adj o)
  exact .inl (mem_inter.mp (s.inside h)).2

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.open_interval
