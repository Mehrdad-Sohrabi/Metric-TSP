import Reservations.PathAdvanceFlipPeak

/-!
# A non-stopped claimant sees an unclaimed route all the way

The endpoint need not be a graph neighbor. This is the form needed
for the cut based at the other end of the missed link.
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

theorem route_blocked (hu : U ∈ M.traceSingles) (hz : Z ∈ J \ q.isolates J)
    (v : StrictlyBetween (q.indexed T) J U Z V)
    (bad : V ∉ q.ordinary ∨ q.MainContact H T J V)
    (clean : ∀ W, StrictlyBetween (q.indexed T) J U V W →
      W ∈ q.ordinary ∧ ¬q.MainContact H T J W ∧ W ∉ M.claimants) : False := by
  have uc := M.trace_sub hu
  have uj := (mem_sdiff.mp (M.claimant_away uc)).1
  obtain ⟨W,hw,vw,r⟩ := neighbor_of_reachable (q.indexed T) J (mem_erase.mpr ⟨v.2.1.symm,uj⟩)
    (M.path.tree_connected U uj V v.1)
  have wj := (mem_erase.mp hw).2
  have wc : W ∈ q.ordinary ∧ ¬q.MainContact H T J W := by
    by_cases uw : U = W
    · exact uw ▸ M.clean_claim uc
    have w := (StrictlyBetween.first (q.indexed_forest M.path.tree.acyclic) vw wj
      (mem_erase.mpr ⟨uw,uj⟩) r.symm).flip
    exact ⟨(clean W w).1,(clean W w).2.1⟩
  have wn : W ∈ J \ q.isolates J := mem_sdiff.mpr ⟨wj,fun hi =>
    (mem_sdiff.mp (mem_filter.mp hi).1).2 wc.1⟩
  have heavy := M.path.nonisolate_link wn wc.2 vw.symm (mem_sdiff.mp hz).2
    (v.fork (mem_sdiff.mp hz).1 hw r M.path.tree_connected).symm
  have qualifies := M.qualifies hz v bad heavy r
  have vi : V ∈ J \ q.isolates J := mem_sdiff.mpr ⟨v.1,fun hi =>
    q.isolate_no_heavy M.path.rel.1 M.path.base hi heavy.symm⟩
  have trace : M.OpenTrace U V := ⟨uc,vi,clean⟩
  exact M.visible_next hu trace v.2.1.symm wc.1 wc.2 heavy.symm r qualifies

theorem open_route (hu : U ∈ M.traceSingles) (hz : Z ∈ J \ q.isolates J) (uz : U ≠ Z)
    (unclaimed : ∀ V, StrictlyBetween (q.indexed T) J U Z V → V ∉ M.claimants) :
    M.OpenTrace U Z ∧ ¬q.barrier H T J Z := by
  have uc := M.trace_sub hu
  have uj := (mem_sdiff.mp (M.claimant_away uc)).1
  let F := J.filter fun A => StrictlyBetween (q.indexed T) J U Z A ∧
    (A ∉ q.ordinary ∨ q.MainContact H T J A)
  have clean : ∀ V, V ∉ F := by
    intro V member
    obtain ⟨A,ha,least⟩ := exists_min_image F
      (fun A => (cluster (q.indexed T) (J.erase A) U).card) ⟨V,member⟩
    obtain ⟨_,a,bad⟩ := mem_filter.mp ha
    apply M.route_blocked hu hz a bad
    intro W w
    have w' := a.before M.path.tree_connected uj w
    have avoid : W ∉ F := fun hw => (least W hw).not_gt (w.closer M.path.tree_connected uj)
    refine ⟨?_,fun main => avoid (mem_filter.mpr ⟨w.1,w',.inr main⟩),unclaimed W w'⟩
    by_contra no
    exact avoid (mem_filter.mpr ⟨w.1,w',.inl no⟩)
  have s : M.OpenTrace U Z := by
    refine ⟨uc,hz,fun V v => ⟨?_,?_,unclaimed V v⟩⟩
    · by_contra no
      exact clean V (mem_filter.mpr ⟨v.1,v,.inl no⟩)
    exact fun main => clean V (mem_filter.mpr ⟨v.1,v,.inr main⟩)
  have zj := (mem_sdiff.mp hz).1
  obtain ⟨W,hw,zw,r⟩ := neighbor_of_reachable (q.indexed T) J (mem_erase.mpr ⟨uz,uj⟩)
    (M.path.tree_connected U uj Z zj)
  have wj := (mem_erase.mp hw).2
  have wc : W ∈ q.ordinary ∧ ¬q.MainContact H T J W := by
    by_cases uw : U = W
    · exact uw ▸ M.clean_claim uc
    have w := (StrictlyBetween.first (q.indexed_forest M.path.tree.acyclic) zw wj
      (mem_erase.mpr ⟨uw,uj⟩) r.symm).flip
    exact ⟨(s.2.2 W w).1,(s.2.2 W w).2.1⟩
  have wn : W ∈ J \ q.isolates J := mem_sdiff.mpr ⟨wj,fun hi =>
    (mem_sdiff.mp (mem_filter.mp hi).1).2 wc.1⟩
  have heavy := M.path.nonisolate_link wn wc.2 zw.symm (mem_sdiff.mp hz).2 (.refl _)
  exact ⟨s,M.visible_next hu s uz wc.1 wc.2 heavy.symm r⟩

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.open_route
