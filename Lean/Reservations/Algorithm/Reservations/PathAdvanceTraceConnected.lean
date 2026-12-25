import Reservations.PathAdvanceTracePending

/-!
# Every open trace stays in one heavy component

From the destination, follow the tree backwards one edge at a time.
The predecessor is ordinary and non-main, so an edge leading toward
a non-isolate must be retained.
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
variable {M : q.BranchBatch H T J}

theorem OpenTrace.retained {Z : Piece n} (s : M.OpenTrace U Z) :
    (remaining (q.indexed H) J).Reachable U Z := by
  by_cases uz : U = Z
  · subst Z
    exact .refl _
  have uj := (mem_sdiff.mp (M.claimant_away s.1)).1
  have zj := (mem_sdiff.mp s.2.1).1
  obtain ⟨W,hw,zw,r⟩ := neighbor_of_reachable (q.indexed T) J (mem_erase.mpr ⟨uz,uj⟩)
    (M.path.tree_connected U uj Z zj)
  have wj := (mem_erase.mp hw).2
  have next (wo : W ∈ q.ordinary) (wm : ¬q.MainContact H T J W) :
      (remaining (q.indexed H) J).Adj W Z := by
    have wn : W ∈ J \ q.isolates J := mem_sdiff.mpr ⟨wj,fun hi =>
      (mem_sdiff.mp (mem_filter.mp hi).1).2 wo⟩
    exact ⟨M.path.nonisolate_link wn wm zw.symm (mem_sdiff.mp s.2.1).2 (.refl _),wj,zj⟩
  by_cases uw : U = W
  · subst W
    exact (next (M.clean_claim s.1).1 (M.clean_claim s.1).2).reachable
  have w := (StrictlyBetween.first (q.indexed_forest M.path.tree.acyclic) zw wj
    (mem_erase.mpr ⟨uw,uj⟩) r.symm).flip
  have dec := w.closer M.path.tree_connected uj
  exact (OpenTrace.retained (s.shorten w)).trans
    (next (s.2.2 W w).1 (s.2.2 W w).2.1).reachable
termination_by (cluster (q.indexed T) (J.erase Z) U).card
decreasing_by exact dec

theorem Pressed.same_tree (h : M.Pressed U W) (hv : V ∈ M.traceSenders W) :
    (remaining (q.indexed H) J).Reachable V U :=
  (M.sender_approach h.terminal h.owns hv).1.retained

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.Pressed.same_tree
