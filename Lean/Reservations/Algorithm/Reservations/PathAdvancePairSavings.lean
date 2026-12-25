import Reservations.PathAdvanceMarkedSlack

/-! # One unused turn, or a distinct first ordinary neighbor at every end -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)

theorem all_turns (hx : x ∈ subtourLP n) (hq : q.Full) (tight : A.unusedTurns < 0.00955) :
    A.skipped.image A.peer = q.twoTerminals J ∪ M.visibleStops := by
  have full : (q.twoTerminals J).card + M.visibleStops.card ≤ A.skipped.card := by
    by_contra! low
    have cast := (Nat.cast_le (α:=ℝ)).mpr (Nat.succ_le_of_lt low)
    push_cast at cast
    unfold unusedTurns at tight
    linarith only [tight,cast,A.turn_slack_nn hx hq]
  have inj : Set.InjOn A.peer (↑A.skipped : Set (Piece n)) := by
    intro U hu V hv eq
    have lim : (A.skipped.filter (fun W => A.peer W = A.peer V)).card ≤ 1 := by
      rcases mem_union.mp (A.skipped_maps hv) with t|t
      · exact A.terminal_fiber t
      exact A.visible_fiber t
    exact card_le_one.mp lim U (mem_filter.mpr ⟨hu,eq⟩) V (mem_filter.mpr ⟨hv,rfl⟩)
  apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ h => A.skipped_maps h))
  rw [card_image_of_injOn inj]
  exact (card_union_le _ _).trans full

theorem weak_turn (hx : x ∈ subtourLP n) (hq : q.Full) (tight : A.unusedTurns < 0.00955)
    (hu : U ∈ M.traceSingles) : 0 < M.traceDue U := by
  have a := single_le_sum (s:=M.traceSingles)
    (f:=fun V => max 0 (((Column.R:ℝ)-1)-M.traceRate V)) (fun _ _ => le_max_left _ _) hu
  have b := sum_nonneg (s:=A.skipped) fun _ hv => A.skipped_nonneg hx hq hv
  have h := A.turn_slack_le.trans_lt tight
  unfold turnSlack at h
  by_contra! no
  have rate : M.traceRate U ≤ 0 := mul_nonpos_of_nonneg_of_nonpos tariff_values.2.1 no
  have base : (1.16:ℝ) ≤ Column.R := by
    norm_num [Column.R,Column.B,Column.f,Column.v,Column.zeta,Column.mu,Column.rho]
  linarith only [h,b,base,rate,(le_max_right _ _).trans a]

theorem omitted_turn (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ A.skipped)
    (due : M.traceRate U ≤ ((Column.R:ℝ)-1)+M.singleFees U) :
    0.00955 ≤ A.unusedTurns + 0.2*M.singleFees U := by
  have a := sum_nonneg (s:=M.traceSingles)
    (f:=fun V => max 0 (((Column.R:ℝ)-1)-M.traceRate V)) (fun _ _ => le_max_left _ _)
  have b := single_le_sum (s:=A.skipped) (fun _ hv => A.skipped_nonneg hx hq hv) hu
  have h := A.turn_slack_le
  unfold turnSlack at h
  linarith only [a,b,h,due]

theorem assigned_ends (hx : x ∈ subtourLP n) (hq : q.Full) (tight : A.unusedTurns < 0.00955) :
    ∃ p : Piece n → Piece n, ∀ W ∈ q.marked J \ q.isolates J,
      p W ∈ A.skipped ∧ A.peer (p W) = W := by
  have each (W) (hw : W ∈ q.marked J \ q.isolates J) : W ∈ A.skipped.image A.peer := by
    rw [A.all_turns hx hq tight]
    exact mem_union_left _ (mem_sdiff.mpr ⟨q.mark_terminal_base J (mem_sdiff.mp hw).1,
      (mem_sdiff.mp hw).2⟩)
  choose! p hp using fun W hw => mem_image.mp (each W hw)
  exact ⟨p,hp⟩

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.assigned_ends
