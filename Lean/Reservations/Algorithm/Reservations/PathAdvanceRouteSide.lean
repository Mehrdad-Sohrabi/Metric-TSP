import Reservations.PathAdvanceBranchCut

/-!
# Every nonowner touching the same isolate lies in the opposite branch

A failed arrow into an ordinary branch forces a separating chord
outside both retained branches. This prevents a second contact at
the same isolate from lying in the direction of the failed arrow.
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

namespace BranchArrow
variable (a : q.BranchArrow H T J e U X)
include a

theorem not_back
    (v : Interior R.graph (q.indexed H) J U X Y) (hx : X ∈ q.ordinary) :
    ∃ D ∈ q.neighbors U, D ≠ X ∧
      ¬(remaining (q.indexed T) (J.erase U)).Reachable Y D := by
  by_contra! hn
  have hj := a.b.rel.1
  have hb := (mem_filter.mp hj).1
  obtain ⟨uj,uo⟩ := mem_inter.mp a.owner
  have kept := candidate_full hj a.b.base a.b.tree a.b.keeps a.owner a.edge a.labelEq a.adj (.inl hx)
  have full : Residual.FullAt R.graph (q.indexed T) J U := by
    refine ⟨uj,q.ordinary_degree hb uj uo,fun D hd => ⟨?_,?_⟩⟩
    · intro he
      by_cases dx : D = X
      · exact dx.symm ▸ a.usable_link
      have near : D ∈ q.neighbors U :=
        mem_filter.mpr ⟨q.blocks.sub _ hb hd,a.b.block_tree he⟩
      have hy : Y ∈ usable R.graph J U := by rw [v.full]; simp
      by_cases dy : D = Y
      · exact dy.symm ▸ hy
      have uy := q.indexed_mono a.b.keeps ((kept.2.2 Y (mem_usable.mp hy).1).mpr hy)
      exact (forest_split (q.indexed_forest a.b.tree.acyclic) uy he (Ne.symm dy) (hn D near dx)).elim
    intro h
    exact q.indexed_mono a.b.keeps ((kept.2.2 D hd).mpr h)
  have xj := (mem_usable.mp a.usable_link).1
  obtain ⟨Z,b,hz⟩ := full.has_other (q.indexed_forest a.b.tree.acyclic) xj
    (q.indexed_mono a.b.keeps a.adj)
  have zy : Z = Y := by
    have hz' := (full.2.2 Z (mem_erase.mp b.right.1).2).mp hz
    rw [v.full,mem_insert,mem_singleton] at hz'
    exact hz'.resolve_left b.different.symm
  subst Z
  have ht : Testable R.graph (q.indexed T) J U X Y := by
    intro V hv he hvx
    exact hn V (mem_filter.mpr ⟨q.blocks.sub _ hb hv,he⟩) hvx
  exact (mem_sdiff.mp a.edge).2 (mem_filter.mpr ⟨a.b.keeps (mem_sdiff.mp a.edge).1,_,_,
    q.options_mem.mpr ⟨xj,uo,Y,b,ht⟩,a.labelEq⟩)

theorem nonowner_branch (eligible : q.branchEligible H T J U X)
    (v : Interior R.graph (q.indexed H) J U X Y)
    (wi : W ∈ q.isolates J) (hw : W ∈ q.neighbors U)
    (outside : W ∉ q.pendantSet H T J U) :
    (remaining (q.indexed T) (J.erase U)).Reachable Y W := by
  have uj := (mem_inter.mp a.owner).1
  have wx : W ≠ X := by
    intro eq
    subst W
    exact q.isolate_no_heavy a.b.rel.1 a.b.base wi a.adj.symm
  have we := mem_erase.mpr ⟨(q.neighbors_mem hw).2.ne.symm,(mem_sdiff.mp (mem_filter.mp wi).1).1⟩
  have hr := q.block_spanning (mem_filter.mp a.b.rel.1).1 a.b.tree W (mem_erase.mp we).2 U uj
  obtain ⟨Z,hz,uz,r⟩ := neighbor_of_reachable (q.indexed T) J we hr
  by_cases core : (q.indexed H).Adj U Z
  · rcases v.limited Z (mem_erase.mp hz).2 core with rfl|rfl
    · exact (outside (a.in_branch eligible hw wx (mem_cluster.mpr ⟨we,r.symm⟩))).elim
    exact r.symm
  exact (outside (a.b.extra_branch a.owner eligible.1 uz core r.symm)).elim

theorem other_contact (eligible : q.branchEligible H T J U X)
    (v : Interior R.graph (q.indexed H) J U X Y)
    (wi : W ∈ q.isolates J) (hw : W ∈ q.neighbors U)
    (outside : W ∉ q.pendantSet H T J U)
    (vo : V ∈ J ∩ q.ordinary) (ne : V ≠ U) (vw : R.graph.Adj V W) :
    ¬(remaining (q.indexed T) (J.erase U)).Reachable X V := by
  intro r
  have vj := mem_erase.mpr ⟨ne,(mem_inter.mp vo).1⟩
  have hx : X ∈ q.ordinary := by
    rcases eligible.2 with h|⟨leaf,main⟩
    · exact h
    rcases q.branch_sub a.b.rel.1 a.b.base a.b.keeps leaf main (mem_cluster.mpr ⟨vj,r⟩) with eq|⟨C,hc,h⟩
    · exact eq ▸ (mem_inter.mp vo).2
    exact ((mem_sdiff.mp (mem_filter.mp (component_sub hc.1 h)).1).2 (mem_inter.mp vo).2).elim
  obtain ⟨D,hd,dx,no⟩ := a.not_back v hx
  have adj := (q.neighbors_mem hd).2
  have dj := q.witness_neighbors (mem_filter.mp a.b.rel.1).1 v.inside (mem_inter.mp a.owner).2 hd
  have dj' := mem_erase.mpr ⟨adj.ne.symm,dj⟩
  have miss : D ∉ usable R.graph J U := by
    rw [v.full,mem_insert,mem_singleton]
    exact not_or.mpr ⟨dx,fun eq => no (by rw [eq])⟩
  have no' : ¬(remaining (q.indexed T) (J.erase U)).Reachable X D :=
    fun h => a.clear hx D hd dx (mem_cluster.mpr ⟨dj',h⟩)
  let K := (J.erase U).erase D
  have sub {P} (h : ¬(remaining (q.indexed T) (J.erase U)).Reachable P D) :
      cluster (q.indexed T) (J.erase U) P ⊆ K := by
    intro L hl
    obtain ⟨m,t⟩ := mem_cluster.mp hl
    exact mem_erase.mpr ⟨fun eq => h (eq ▸ t),m⟩
  have move {P Q : Piece n} (h : ¬(remaining (q.indexed T) (J.erase U)).Reachable P D)
      (pj : P ∈ J.erase U) (qj : Q ∈ J.erase U)
      (r : (remaining (q.indexed T) (J.erase U)).Reachable P Q) :
      Q ∈ K ∧ (remaining R.graph K).Reachable P Q := by
    have qh := mem_cluster.mpr ⟨qj,r⟩
    exact ⟨sub h qh,(cluster_connected (q.indexed T) pj _ (cluster_self _ pj) _ qh).mono
      ((remaining_le a.b.block_tree _).trans (remaining_mono _ (sub h)))⟩
  have wj := mem_erase.mpr ⟨(q.neighbors_mem hw).2.ne.symm,(mem_sdiff.mp (mem_filter.mp wi).1).1⟩
  obtain ⟨vk,xv⟩ := move no' v.flip.right.1 vj r
  obtain ⟨wk,yw⟩ := move no v.right.1 wj (a.nonowner_branch eligible v wi hw outside)
  exact chord_separates (mem_filter.mp a.b.rel.1).2 v.inside v.full dj adj miss
    (xv.trans ((Adj.reachable (show (remaining R.graph K).Adj V W from ⟨vw,vk,wk⟩)).trans yw.symm))

end BranchArrow
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchArrow.other_contact
