import Reservations.PathAdvanceTraceAttachment

/-!
# The two estimates of one missed ordinary link

A foreign pendant cannot be seen from both ends of a charged edge.
If the second end is itself a claimant, its other missed edge must
point away from the first, pinning its other charges to its own set.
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

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)

def peer (U) := M.tip (A.link U)

theorem picked (hu : U ∈ M.traceSingles) :
    q.BranchArrow H T J (A.link U) U (A.peer U) := M.assigned (A.member U hu)

theorem peer_away (hu : U ∈ M.traceSingles) : A.peer U ∈ J \ q.isolates J :=
  mem_sdiff.mpr ⟨(mem_usable.mp (A.picked hu).usable_link).1,
    fun h => q.isolate_no_heavy M.path.rel.1 M.path.base h (A.picked hu).adj.symm⟩

theorem tip_clear (hu : U ∈ M.traceSingles) : ¬q.barrier H T J (A.peer U) :=
  M.boundary_clear (M.trace_sub hu) (M.trace_clear hu) (A.peer_away hu)
    (mem_usable.mp (A.picked hu).usable_link).2.1

theorem opposite_tip {f : Label q.final.card} (hu : U ∈ M.traceSingles)
    (hf : f ∈ M.fiber (A.peer U)) : M.tip f ≠ U := by
  have a := A.picked hu
  have b := M.assigned hf
  intro eq
  have same : f = A.link U := Sym2.map.injective q.U_inj
    (by rw [b.labelEq,eq,a.labelEq]; exact Sym2.eq_swap)
  subst f
  exact a.adj.ne ((mem_filter.mp (A.member U hu)).2.symm.trans (mem_filter.mp hf).2)

theorem separate (hu : U ∈ M.traceSingles) (wi : W ∈ q.isolates J)
    (uw : W ∈ q.neighbors U) (xw : W ∈ q.neighbors (A.peer U)) :
    W ∈ q.pendantSet H T J U := by
  have a := A.picked hu
  have x := A.peer_away hu
  have wj := (mem_sdiff.mp (mem_filter.mp wi).1).1
  have wu := (q.neighbors_mem uw).2.ne.symm
  by_contra no
  have r := a.outside_chord (A.good U hu) (mem_sdiff.mp x).1 wj a.adj.ne.symm wu
    (fun h => (mem_sdiff.mp x).2 (q.pendantSet_sub h)) no (q.neighbors_mem xw).2
  exact no (a.in_branch (A.good U hu) uw (q.neighbors_mem xw).2.ne.symm
    (mem_cluster.mpr ⟨mem_erase.mpr ⟨wu,wj⟩,r⟩))

theorem tip_own (hu : U ∈ M.traceSingles) (wi : W ∈ q.isolates J)
    (xw : W ∈ q.neighbors (A.peer U)) (claim : A.peer U ∈ M.claimants)
    (between : StrictlyBetween (q.indexed T) J U W (A.peer U)) :
    W ∈ q.pendantSet H T J (A.peer U) := by
  obtain ⟨_,f,hf,ok⟩ := mem_filter.mp claim
  have a := A.picked hu
  have b := M.assigned hf
  have ne := A.opposite_tip hu hf
  have pair : usable R.graph J (A.peer U) = {M.tip f,U} := by
    have second := q.basis_core M.path.rel.1 M.path.base a.adj.symm
    refine (eq_of_subset_of_card_le (insert_subset b.usable_link (singleton_subset_iff.mpr second))
      ?_).symm
    rw [q.ordinary_degree (mem_filter.mp M.path.rel.1).1 between.1 (M.clean_claim claim).1,card_pair ne]
  have wj := (mem_sdiff.mp (mem_filter.mp wi).1).1
  have wx := mem_erase.mpr ⟨between.2.2.1.symm,wj⟩
  obtain ⟨Y,_,xy,r⟩ := neighbor_of_reachable (q.indexed T) J wx
    (M.path.tree_connected W wj (A.peer U) between.1)
  by_cases h : (q.indexed H).Adj (A.peer U) Y
  · have choice := q.basis_core M.path.rel.1 M.path.base h
    rw [pair,mem_insert,mem_singleton] at choice
    rcases choice with eq|eq
    · subst Y
      exact b.in_branch ok xw (fun e => q.isolate_no_heavy M.path.rel.1 M.path.base
        (e ▸ wi) b.adj.symm) (mem_cluster.mpr ⟨wx,r.symm⟩)
    exact (between.2.2.2 (eq ▸ r.symm)).elim
  exact M.path.extra_branch b.owner ok.1 xy h r.symm

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.tip_own
