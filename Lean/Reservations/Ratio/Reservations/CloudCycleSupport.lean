import Reservations.PathAdvanceFlipBill
import Reservations.PathTodayActiveStrings
import Reservations.PathBridgeShare

/-!
# Pendant traces avoid the support of all surviving cycles

A trace starts on a string with a chord to an isolate. This prevents
the entire string from meeting a surviving cycle. At a terminal the
restricted heavy basis would supply a second retained edge. That would
trigger the stopping rule, so even a terminal tip avoids the support.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace CycleSet
variable (C : q.CycleSet J)

theorem neighbor_in_support (hj : J ∈ q.cyclic) (hu : U ∈ C.interior)
    (hv : V ∈ q.neighbors U) : V ∈ q.vertices C.pool J := by
  obtain ⟨hw,ho⟩ := mem_inter.mp hu
  have hr := q.path_inside hj C.sub C.solid hw ho hv
  exact propagate_reachable hr (fun W => W ∈ q.vertices C.pool J) hw
    fun _ _ _ h => (q.vertices_of_adj C.in_block h.1).2

theorem retained_edge (b : q.BranchForest H T J)
    (h : (q.indexed (q.heavyPool J)).Adj U V)
    (away : U ∉ q.vertices C.pool J) : (q.indexed H).Adj U V := by
  obtain ⟨i,j,rfl,rfl,ha⟩ := h
  have he : s(i,j) ∈ H := by
    by_contra no
    have miss : s(i,j) ∈ C.pool \ H := by
      rw [(C.restriction b.rel b.base).2]
      exact mem_sdiff.mpr ⟨(edgeGraph_adj.mp ha).1,no⟩
    exact away (q.vertices_of_adj C.in_block
      (q.adj_of_mem C.in_region (mem_sdiff.mp miss).1)).1
  exact ⟨i,j,rfl,rfl,edgeGraph_adj.mpr ⟨he,ha.ne⟩⟩

theorem retained_neighbor (b : q.BranchForest H T J) (hz : Z ∈ q.vertices C.pool J) :
    ∃ Y ∈ q.vertices C.pool J, (q.indexed H).Adj Z Y := by
  obtain ⟨hj,V,hv⟩ := mem_filter.mp hz
  have ne := hv.ne
  obtain ⟨i,j,rfl,rfl,ha⟩ := hv
  have hr : (remaining (q.indexed (H ∩ C.pool)) J).Reachable (q.U i) (q.U j) := by
    apply q.block_reach (inter_subset_right.trans C.in_block)
    rw [(C.restriction b.rel b.base).1.reach]
    exact ha.reachable
  let P := ∃ Y ∈ q.vertices C.pool J, (q.indexed H).Adj (q.U i) Y
  have a : q.U i = q.U j ∨ P := by
    refine propagate_reachable hr (fun W => q.U i = W ∨ P) (.inl rfl) ?_
    intro W Y hw h
    rcases hw with rfl|h'
    · exact .inr ⟨Y,(q.vertices_of_adj C.in_block
        (q.indexed_mono (show H ∩ C.pool ⊆ C.pool from inter_subset_right) h.1)).2,
        q.indexed_mono inter_subset_left h.1⟩
    exact .inr h'
  exact a.resolve_left ne

theorem retained_tip_off (b : q.BranchForest H T J)
    (good : ¬q.barrier H T J Z) (ht : Z ∈ q.terminals J)
    (hu : U ∈ J ∩ q.ordinary) (uz : (core R.graph J).Adj U Z)
    (away : U ∉ q.vertices C.pool J) : Z ∉ q.vertices C.pool J := by
  intro active
  obtain ⟨Y,hy,zy⟩ := C.retained_neighbor b active
  have zu := C.retained_edge b (q.ordinary_link b.rel.1 (mem_inter.mp hu).1
    (mem_inter.mp hu).2 (mem_usable.mpr ⟨(mem_sdiff.mp ht).1,uz⟩)) away
  apply good
  refine .inr ⟨ht,?_⟩
  rw [q.neighbor_valence (b.base.sub.trans inter_subset_right)]
  exact one_lt_card.mpr ⟨U,mem_filter.mpr ⟨(mem_inter.mp hu).1,zu.symm⟩,Y,
    mem_filter.mpr ⟨(mem_filter.mp hy).1,zy⟩,fun eq => away (eq.symm ▸ hy)⟩

theorem off_unique (b : q.BranchForest H T J) (off : Z ∉ q.vertices C.pool J)
    (good : ¬q.barrier H T J Z) (ht : Z ∈ q.terminals J) (hu : U ∈ J ∩ q.ordinary)
    (hv : V ∈ J ∩ q.ordinary) (uz : (core R.graph J).Adj U Z)
    (vz : (core R.graph J).Adj V Z) : U = V := by
  have hit (P) (hp : P ∈ J ∩ q.ordinary) (pz : (core R.graph J).Adj P Z) :
      (q.indexed H).Adj Z P :=
    C.retained_edge b (q.ordinary_link b.rel.1 (mem_inter.mp hp).1 (mem_inter.mp hp).2
      (mem_usable.mpr ⟨(mem_sdiff.mp ht).1,pz⟩)).symm off
  by_contra ne
  apply good
  refine .inr ⟨ht,?_⟩
  rw [q.neighbor_valence (b.base.sub.trans inter_subset_right)]
  exact one_lt_card.mpr ⟨U,mem_filter.mpr ⟨(mem_inter.mp hu).1,hit U hu uz⟩,V,
    mem_filter.mpr ⟨(mem_inter.mp hv).1,hit V hv vz⟩,ne⟩

theorem off_claimant {M : q.BranchBatch H T J} (hu : U ∈ M.claimants) :
    U ∉ q.vertices C.pool J := by
  obtain ⟨_,e,he,ok⟩ := mem_filter.mp hu
  have a := M.assigned he
  obtain ⟨W,hW,hw⟩ := a.chord ok
  intro active
  exact q.isolated_out M.path.rel.1 C.sub
    (C.neighbor_in_support M.path.rel.1 (mem_inter.mpr ⟨active,(mem_inter.mp a.owner).2⟩) hw)
    (q.pendantSet_sub hW)

theorem off_segment (a : q.TraceDirection H T J U X) (s : q.TwinSegment J U X Z I)
    (off : U ∉ q.vertices C.pool J) (hw : W ∈ insert U I) :
    W ∉ q.vertices C.pool J := by
  rcases mem_insert.mp hw with rfl|hw
  · exact off
  intro active
  have hj := a.b.rel.1
  have hW : W ∈ J.erase Z := mem_erase.mpr ⟨fun eq => s.right (eq ▸ hw),(mem_inter.mp (s.inside hw)).1⟩
  have hU : U ∈ J.erase Z := mem_erase.mpr ⟨s.different,(mem_inter.mp a.owner).1⟩
  have reach := (mem_filter.mp hj).2.erase Z s.tip W hW U hU
  have hu : U ∈ I ∧ U ∈ q.vertices C.pool J := by
    refine propagate_reachable reach (fun V => V ∈ I ∧ V ∈ q.vertices C.pool J) ⟨hw,active⟩ ?_
    intro V Y hv e
    have near : Y ∈ q.neighbors V := mem_filter.mpr
      ⟨q.blocks.sub _ (mem_filter.mp hj).1 (mem_erase.mp e.2.2).2,e.1⟩
    have hit := C.neighbor_in_support hj
      (mem_inter.mpr ⟨hv.2,(mem_inter.mp (s.inside hv.1)).2⟩) near
    have h := (mem_insert.mp (s.closed V hv.1 near)).resolve_left (fun eq => off (eq ▸ hit))
    exact ⟨(mem_insert.mp h).resolve_left (mem_erase.mp e.2.2).1,hit⟩
  exact off hu.2

theorem off_tip (a : q.TraceDirection H T J U X) (s : q.TwinSegment J U X Z I)
    (off : U ∉ q.vertices C.pool J) (good : ¬q.barrier H T J Z) :
    Z ∉ q.vertices C.pool J := by
  by_cases zo : Z ∈ q.ordinary
  · have near : U ∈ q.neighbors Z := mem_filter.mpr
      ⟨q.ordinary_final (mem_inter.mp a.owner).2,(q.neighbors_mem s.supported).2.symm⟩
    exact fun h => off (C.neighbor_in_support a.b.rel.1 (mem_inter.mpr ⟨h,zo⟩) near)
  obtain ⟨W,hw,wz⟩ := a.tip_hit s
  exact C.retained_tip_off a.b good (mem_sdiff.mpr ⟨s.tip,zo⟩)
    (insert_subset a.owner s.inside hw) wz (C.off_segment a s off hw)

end CycleSet

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan) (C : q.CycleSet J)

theorem off_forward (hu : U ∈ M.traceSingles) :
    A.far U ∉ q.vertices C.pool J :=
  C.off_tip (A.arrow hu) (A.segment U hu) (C.off_claimant (M.trace_sub hu)) (A.clear U hu)

theorem off_peer (hu : U ∈ A.reversals) :
    A.peer U ∉ q.vertices C.pool J := by
  have a := A.reverse hu
  have near := q.usable_neighbors (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1) _ a.usable_link
  exact fun h => C.off_claimant (M.trace_sub (mem_filter.mp hu).1)
    (C.neighbor_in_support M.path.rel.1 (mem_inter.mpr ⟨h,(mem_inter.mp a.owner).2⟩) near)

theorem ReturnPlan.off_reverse {A : M.TracePlan} (B : A.ReturnPlan) (hu : U ∈ A.reversals) :
    B.far U ∉ q.vertices C.pool J :=
  C.off_tip (A.reverse hu) (B.segment U hu) (A.off_peer C hu) (B.clear U hu)

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.off_forward
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.ReturnPlan.off_reverse
