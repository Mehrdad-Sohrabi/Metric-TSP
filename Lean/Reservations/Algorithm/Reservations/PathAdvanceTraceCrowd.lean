import Reservations.PathAdvanceTraceAnchor

/-!
# At most two foreign senders per charged isolate

Every sender sees the same ordinary attachment vertex. The open-trace
bound limits the other senders to two. Thus only the two-sender,
one-double configuration can defeat an isolate's peak bond.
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

theorem sender_approach (wi : W ∈ q.isolates J) (own : W ∈ q.pendantSet H T J V)
    (hu : U ∈ M.traceSenders W) :
    M.OpenTrace U V ∧ ¬q.barrier H T J V := by
  obtain ⟨us,uw⟩ := mem_filter.mp hu
  obtain ⟨Z,wz,openZ,good⟩ := M.reaches_pendant wi us (q.neighbors_mem uw).2
  have eq : Z = V := by
    by_contra ne
    exact disjoint_left.mp (q.pendantSet_disjoint ne) wz own
  exact eq ▸ And.intro openZ good

theorem foreign_two (wi : W ∈ q.isolates J) (own : W ∈ q.pendantSet H T J V) :
    ((M.traceSenders W).erase V).card ≤ 2 := by
  refine M.approach_two (Z:=V) ?_
  intro U hu
  obtain ⟨ne,hu⟩ := mem_erase.mp hu
  obtain ⟨op,bar⟩ := M.sender_approach wi own hu
  exact ⟨op,ne,bar⟩

theorem sender_cap (wi : W ∈ q.isolates J) : (M.traceSenders W).card ≤ 3 := by
  rcases (M.traceSenders W).eq_empty_or_nonempty with e|⟨U,hu⟩
  · simp [e]
  obtain ⟨us,uw⟩ := mem_filter.mp hu
  obtain ⟨V,wv,_⟩ := M.reaches_pendant wi us (q.neighbors_mem uw).2
  have two := M.foreign_two wi wv
  by_cases v : V ∈ M.traceSenders W
  · rw [card_erase_of_mem v] at two
    omega
  rw [erase_eq_of_notMem v] at two
  exact two.trans (by decide)

theorem pressure (hx : x ∈ subtourLP n) (wi : W ∈ q.isolates J) (bad : M.unmet W) :
    ∃ U, M.Pressed U W := by
  obtain ⟨V,hv,own⟩ := M.unmet_pair (M.sender_cap wi) hx wi bad
  have no : V ∉ M.traceSenders W := fun h =>
    (mem_sdiff.mp hv).2 (mem_sdiff.mp (mem_filter.mp h).1).1
  have two := M.foreign_two wi own
  rw [erase_eq_of_notMem no] at two
  exact M.pressured two hx wi bad

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.pressure
