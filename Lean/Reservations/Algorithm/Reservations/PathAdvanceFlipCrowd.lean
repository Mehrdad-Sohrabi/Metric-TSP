import Reservations.PathAdvanceFlipPeer

/-!
# At most two foreign contributors after reversing estimates

The claimant remains the source even when the other endpoint
is used for the cut. Its route therefore competes for the same
two incoming directions at the ordinary attachment vertex.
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

def reversals := M.traceSingles.filter fun U =>
  A.peer U ∈ q.ordinary ∧ A.peer U ∉ M.visibleStops

def contributors (W) := M.traceSingles.filter fun U =>
  W ∈ q.neighbors U ∨ (U ∈ A.reversals ∧ W ∈ q.neighbors (A.peer U))

theorem reverse_route (hu : U ∈ M.traceSingles) (wi : W ∈ q.isolates J)
    (xw : W ∈ q.neighbors (A.peer U)) :
    ∃ V, W ∈ q.pendantSet H T J V ∧ M.OpenTrace U V ∧ ¬q.barrier H T J V := by
  refine M.follows_pendant wi hu ?_
  intro V v claim
  by_cases eq : V = A.peer U
  · subst V
    exact A.tip_own hu wi xw claim v
  obtain ⟨_,f,hf,ok⟩ := mem_filter.mp claim
  have ui := M.claimant_away (M.trace_sub hu)
  have xi := A.peer_away hu
  have wj := (mem_sdiff.mp (mem_filter.mp wi).1).1
  have ux : (remaining (q.indexed T) (J.erase V)).Adj U (A.peer U) :=
    ⟨q.indexed_mono M.path.keeps (A.picked hu).adj,
      mem_erase.mpr ⟨v.2.1.symm,(mem_sdiff.mp ui).1⟩,
      mem_erase.mpr ⟨Ne.symm eq,(mem_sdiff.mp xi).1⟩⟩
  by_contra no
  exact v.2.2.2 (ux.reachable.trans ((M.assigned hf).outside_chord ok (mem_sdiff.mp xi).1
    wj (Ne.symm eq) v.2.2.1.symm (fun h => (mem_sdiff.mp xi).2 (q.pendantSet_sub h))
    no (q.neighbors_mem xw).2))

theorem contributor_route (wi : W ∈ q.isolates J) (hu : U ∈ A.contributors W) :
    ∃ V, W ∈ q.pendantSet H T J V ∧ M.OpenTrace U V ∧ ¬q.barrier H T J V := by
  obtain ⟨us,uw|⟨_,xw⟩⟩ := mem_filter.mp hu
  · exact M.reaches_pendant wi us (q.neighbors_mem uw).2
  exact A.reverse_route us wi xw

theorem foreign_limit (wi : W ∈ q.isolates J) (own : W ∈ q.pendantSet H T J V) :
    ((A.contributors W).erase V).card ≤ 2 := by
  refine M.approach_two (Z:=V) ?_
  intro U membership
  obtain ⟨ne,hu⟩ := mem_erase.mp membership
  obtain ⟨Y,wy,op,good⟩ := A.contributor_route wi hu
  have eq : Y = V := by
    by_contra diff
    exact disjoint_left.mp (q.pendantSet_disjoint diff) wy own
  subst Y
  exact ⟨op,ne,good⟩

theorem contributor_limit (wi : W ∈ q.isolates J) : (A.contributors W).card ≤ 3 := by
  rcases (A.contributors W).eq_empty_or_nonempty with empty|⟨U,hu⟩
  · simp [empty]
  obtain ⟨V,wv,_⟩ := A.contributor_route wi hu
  have two := A.foreign_limit wi wv
  by_cases v : V ∈ A.contributors W
  · rw [card_erase_of_mem v] at two
    omega
  rw [erase_eq_of_notMem v] at two
  exact two.trans (by decide)

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.contributor_limit
