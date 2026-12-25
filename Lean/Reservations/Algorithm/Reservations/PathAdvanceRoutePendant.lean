import Reservations.PathAdvanceRouteCount

/-!
# At most two other senders at a pendant low cut

Removing a pendant isolate leaves all ordinary vertices connected in
the tree. Counting the owner as well gives at most three claimants
adjacent to any low cut on a pendant tree.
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

theorem BranchForest.avoid_pendant (b : q.BranchForest H T J)
    (hw : W ∈ q.pendantSet H T J Z) (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ J ∩ q.ordinary) :
    (remaining (q.indexed T) (J.erase W)).Reachable U V := by
  obtain ⟨C,hc,wc⟩ := mem_biUnion.mp hw
  obtain ⟨_,_,A,att,_⟩ := mem_filter.mp hc
  have out {P} (hp : P ∈ J ∩ q.ordinary) : P ∉ C := fun h =>
    (mem_sdiff.mp (mem_filter.mp (component_sub att.1 h)).1).2 (mem_inter.mp hp).2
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
    (mem_inter.mp hu).1 V (mem_inter.mp hv).1
  have result : if V ∈ C then F A else F V := by
    refine propagate_reachable conn (fun P => if P ∈ C then F A else F P) ?_ ?_
    · rw [ite_eq_right (out hu)]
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
  rw [ite_eq_right (out hv)] at result
  exact result

namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem three_at_low_cut (low : W ∈ q.lowCuts J) (own : W ∈ q.pendantSet H T J Z) :
    (M.claimants.filter fun U => W ∈ q.neighbors U).card ≤ 3 := by
  have ord {U} (hu : U ∈ M.senders W) : U ∈ J ∩ q.ordinary :=
    M.sub (mem_filter.mp (mem_filter.mp hu).1).1
  have h := M.low_senders low (I:=M.senders W) Subset.rfl
    (fun _ hu _ hv => M.path.avoid_pendant own (ord hu) (ord hv))
  have sub : (M.claimants.filter fun U => W ∈ q.neighbors U) ⊆ insert Z (M.senders W) := by
    intro V hv
    obtain ⟨vc,vw⟩ := mem_filter.mp hv
    by_cases vz : V = Z
    · exact mem_insert.mpr (.inl vz)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨vc,vw,fun he =>
      disjoint_left.mp (q.pendantSet_disjoint vz) he own⟩))
  have count := (card_le_card sub).trans (card_insert_le _ _)
  omega

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.three_at_low_cut
