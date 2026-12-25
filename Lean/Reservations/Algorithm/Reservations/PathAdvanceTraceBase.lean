import Reservations.PathAdvanceRouteSpread

/-!
# A pendant owner cannot lie strictly inside a tree path closed by a chord

Removing a pendant of an owner preserves tree paths between all
vertices outside that owner's pendant set. A crossing chord would
violate separation by the owner's own chord.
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

theorem BranchForest.avoid_own (b : q.BranchForest H T J)
    (hw : W ∈ q.pendantSet H T J Z) (hu : U ∈ J) (hv : V ∈ J)
    (nu : U ∉ q.pendantSet H T J Z) (nv : V ∉ q.pendantSet H T J Z) :
    (remaining (q.indexed T) (J.erase W)).Reachable U V := by
  obtain ⟨C,hc,wc⟩ := mem_biUnion.mp hw
  have sub : C ⊆ q.pendantSet H T J Z := fun _ h => mem_biUnion.mpr ⟨C,hc,h⟩
  obtain ⟨_,_,A,att,_⟩ := mem_filter.mp hc
  have out {P} (hp : P ∉ q.pendantSet H T J Z) : P ∉ C := fun h => hp (sub h)
  have exit {X Y} (hx : X ∈ C) (hy : Y ∉ C) (yj : Y ∈ J) (adj : (q.indexed T).Adj X Y) :
      Y = A := by
    have eq : q.indexed T = q.indexed (H ∪ (T \ H)) := by rw [union_sdiff_of_subset b.keeps]
    rw [eq] at adj
    have hk := (q.indexed_union adj).resolve_left
      (q.isolate_no_heavy b.rel.1 b.base (component_sub att.1 hx))
    have yi : Y ∉ q.isolates J := fun h => hy (component_adj att.1 hx h hk)
    have link : (X,Y) ∈ q.attachments H T J C :=
      directed_mem.mpr ⟨hx,mem_sdiff.mpr ⟨yj,yi⟩,hk⟩
    obtain ⟨P,_,pa⟩ := att.2.2
    obtain ⟨f,hf⟩ := card_eq_one.mp att.2.1
    rw [hf] at link pa
    exact (Prod.mk.inj ((mem_singleton.mp link).trans (mem_singleton.mp pa).symm)).2
  let F (P) := (remaining (q.indexed T) (J.erase W)).Reachable U P
  have valid {P} (pj : P ∈ J) (po : P ∉ C) : P ∈ J.erase W :=
    mem_erase.mpr ⟨fun eq => po (eq ▸ wc),pj⟩
  have conn := q.block_spanning (mem_filter.mp b.rel.1).1 b.tree U
    hu V hv
  have result : if V ∈ C then F A else F V := by
    refine propagate_reachable conn (fun P => if P ∈ C then F A else F P) ?_ ?_
    · rw [ite_eq_right (out nu)]
    intro X Y h step
    by_cases xc : X ∈ C
    · rw [ite_eq_left xc] at h
      split
      · exact h
      next yn => exact (exit xc yn step.2.2 step.1).symm ▸ h
    rw [ite_eq_right xc] at h
    split
    next yc => exact exit yc xc step.2.1 step.1.symm ▸ h
    next yn => exact Reachable.trans h (Adj.reachable
      (show (remaining (q.indexed T) (J.erase W)).Adj X Y from
        ⟨step.1,valid step.2.1 xc,valid step.2.2 yn⟩))
  rw [ite_eq_right (out nv)] at result
  exact result


namespace BranchArrow
variable (a : q.BranchArrow H T J e U X) (ok : q.branchEligible H T J U X)
include a ok

theorem toward_outside (own : D ∈ q.pendantSet H T J U)
    (vj : V ∈ J) (vu : V ≠ U) (nv : V ∉ q.pendantSet H T J U) :
    ∃ A ∈ usable R.graph J U, (q.indexed H).Adj U A ∧
      (remaining (q.indexed T) ((J.erase U).erase D)).Reachable V A := by
  have uj := (mem_inter.mp a.owner).1
  have nu : U ∉ q.pendantSet H T J U := fun h =>
    (mem_sdiff.mp (mem_filter.mp (q.pendantSet_sub h)).1).2 (mem_inter.mp a.owner).2
  have reach := a.b.avoid_own own vj uj nv nu
  have v' := mem_erase.mpr ⟨vu,mem_erase.mpr ⟨show V ≠ D from fun eq => nv (eq ▸ own),vj⟩⟩
  obtain ⟨A,_,ua,path⟩ := neighbor_of_reachable (q.indexed T) (J.erase D) v' reach
  rw [erase_right_comm] at path
  have ha : (q.indexed H).Adj U A := by
    by_contra no
    exact nv (a.b.extra_branch a.owner ok.1 ua no
      (path.symm.mono (remaining_mono _ (erase_subset _ _))))
  exact ⟨A,q.basis_core a.b.rel.1 a.b.base ha,ha,path⟩

theorem outside_chord (vj : V ∈ J) (wj : W ∈ J) (vu : V ≠ U) (wu : W ≠ U)
    (nv : V ∉ q.pendantSet H T J U) (nw : W ∉ q.pendantSet H T J U)
    (vw : R.graph.Adj V W) :
    (remaining (q.indexed T) (J.erase U)).Reachable V W := by
  obtain ⟨D,own,ud⟩ := a.chord ok
  obtain ⟨A,ha,_,va⟩ := a.toward_outside ok own vj vu nv
  obtain ⟨B,hb,_,wb⟩ := a.toward_outside ok own wj wu nw
  by_cases eq : A = B
  · subst B
    exact (va.trans wb.symm).mono (remaining_mono _ (erase_subset _ _))
  obtain ⟨uj,uo⟩ := mem_inter.mp a.owner
  have pair : usable R.graph J U = {A,B} := by
    refine (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) ?_).symm
    rw [q.ordinary_degree (mem_filter.mp a.b.rel.1).1 uj uo,card_pair eq]
  have di := q.pendantSet_sub own
  have bad : D ∉ usable R.graph J U := fun h =>
    disjoint_left.mp (mem_filter.mp di).2 (usable_symm uj h) uo
  have no := chord_separates (mem_filter.mp a.b.rel.1).2 uj pair
    (mem_sdiff.mp (mem_filter.mp di).1).1 (q.neighbors_mem ud).2 bad
  let K := (J.erase U).erase D
  have link : (remaining R.graph K).Adj V W :=
    ⟨vw,mem_erase.mpr ⟨fun h => nv (h ▸ own),mem_erase.mpr ⟨vu,vj⟩⟩,
      mem_erase.mpr ⟨fun h => nw (h ▸ own),mem_erase.mpr ⟨wu,wj⟩⟩⟩
  exact (no ((va.symm.mono (remaining_le a.b.block_tree K)).trans
    (link.reachable.trans (wb.mono (remaining_le a.b.block_tree K))))).elim

theorem reverse_branch (wj : W ∈ J) (wu : W ≠ U) (xw : R.graph.Adj X W)
    (cross : (remaining (q.indexed T) (J.erase X)).Reachable U W) :
    W ∈ q.pendantSet H T J U := by
  by_contra nw
  have xj := (mem_usable.mp a.usable_link).1
  have nx : X ∉ q.pendantSet H T J U := fun h =>
    q.isolate_no_heavy a.b.rel.1 a.b.base (q.pendantSet_sub h) a.adj.symm
  have through := a.outside_chord ok xj wj a.adj.ne.symm wu nx nw xw
  have w' := mem_erase.mpr ⟨wu,mem_erase.mpr ⟨xw.ne.symm,wj⟩⟩
  obtain ⟨Y,hy,uy,r⟩ := neighbor_of_reachable (q.indexed T) (J.erase X) w' cross.symm
  exact forest_split (q.indexed_forest a.b.tree.acyclic) (q.indexed_mono a.b.keeps a.adj) uy
    (mem_erase.mp (mem_erase.mp hy).2).1.symm
    (through.trans (r.mono (remaining_mono _ (erase_subset_erase _ (erase_subset _ _)))))

end BranchArrow
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchArrow.outside_chord
#print axioms Reservations.Bands.Region.Schedule.BranchArrow.reverse_branch
