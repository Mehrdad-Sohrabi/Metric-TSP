import Reservations.CloudEndBonusDebit
import Reservations.CloudLayerFees

/-! # Paying all marked ends simultaneously

An unused terminal provides one unspent turn. A skipped turn ending
at an ordinary reversal tip can instead use one fifth of its own
isolate fees, unless its predecessor already has sufficient slack.
Predecessors are chosen injectively, so the slack is not reused.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J E F : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card}

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)

open MissBatch (betaFacts solo solo_nn)

theorem rescued_turn (hx : x ∈ subtourLP n) (hq : q.Full)
    (hv : V ∈ A.reversals) (hu : A.peer V ∈ A.skipped) :
    0.00955 ≤ 0.8*max 0 (((Column.R:ℝ)-1)-M.traceRate V) +
      0.2*(((Column.R:ℝ)-1)+0.04775-M.traceRate (A.peer V)) +
      0.2*M.singleFees (A.peer V) := by
  rcases le_or_gt (M.traceDue V) 0 with low|pos
  · have rate : M.traceRate V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos tariff_values.2.1 low
    have base : (1.16:ℝ) ≤ Column.R := by
      norm_num [Column.R,Column.B,Column.f,Column.v,Column.zeta,Column.mu,Column.rho]
    have fee : 0 ≤ M.singleFees (A.peer V) :=
      sum_nonneg fun _ _ => solo_nn (q.bond_nn hx ..)
    linarith only [fee,base,rate,A.skipped_nonneg hx hq hu,
      le_max_right 0 (((Column.R:ℝ)-1)-M.traceRate V)]
  have us := (mem_sdiff.mp hu).1
  have h := A.adjacent_mass hx hv us pos
  have hf := M.single_cap hx hq (mem_sdiff.mp us).1
  have due : M.traceRate (A.peer V) ≤ ((Column.R:ℝ)-1)+M.singleFees (A.peer V) := by
    refine le_trans ?_ (add_le_add le_rfl (M.singleFees_le hx _))
    rw [add_min]
    apply le_min
    · rw [← betaFacts.2.2.2.2.2.2.1]
      exact mul_le_mul_of_nonneg_left hf tariff_values.2.1
    rw [traceRate]
    linarith only [betaFacts.2.2.2.2.2.1,betaFacts.2.2.2.2.2.2.1,
      mul_le_mul_of_nonneg_left h betaFacts.2.1,
      mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr betaFacts.2.2.2.1)]
  linarith only [due,le_max_left 0 (((Column.R:ℝ)-1)-M.traceRate V)]

theorem rescued_slack (hx : x ∈ subtourLP n) (hq : q.Full) :
    0.00955*(A.rescued.card:ℝ) ≤ A.turnSlack + (∑ W ∈ q.isolates J, A.rescuedFee W) := by
  exact bonus_stack (S:=M.traceSingles) (K:=A.skipped) (R:=A.reversals) (I:=q.isolates J)
    (peer:=A.peer) (rate:=M.traceRate) (fee:=fun U W => solo (q.bond q.F U W))
    (filter_subset _ _) (fun _ hu => A.skipped_nonneg hx hq hu)
    (fun _ hv hu => A.rescued_turn hx hq hv hu)

theorem end_turns (hx : x ∈ subtourLP n) (hq : q.Full)
    (hE : E ⊆ q.marked J \ q.isolates J) :
    0.00955*((E \ A.bonusEnds E).card:ℝ) ≤
      A.unusedTurns + (∑ W ∈ q.isolates J, A.rescuedFee W) := by
  have inj : Set.InjOn A.peer (↑A.skipped : Set (Piece n)) := by
    intro U hu V hv eq
    have lim : (A.skipped.filter (fun W => A.peer W = A.peer V)).card ≤ 1 := by
      rcases mem_union.mp (A.skipped_maps hv) with t|t
      · exact A.terminal_fiber t
      exact A.visible_fiber t
    exact card_le_one.mp lim U (mem_filter.mpr ⟨hu,eq⟩) V (mem_filter.mpr ⟨hv,rfl⟩)
  have count : (E \ A.bonusEnds E).card + A.skipped.card ≤
      (q.twoTerminals J).card + M.visibleStops.card + A.rescued.card :=
    (unassigned_count (I:=A.reversals.image A.peer) A.peer inj (fun _ hu => A.skipped_maps hu)
      ((mark_two hE).trans subset_union_left)).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl)
  have cast := (Nat.cast_le (α:=ℝ)).mpr count
  push_cast at cast
  rw [unusedTurns]
  linarith only [cast,A.rescued_slack hx hq]

theorem high_end_bonus (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full)
    (many : 3 ≤ (q.twoTerminals J).card) :
    0.065*q.endHeight J ≤ A.lossReserve + A.unusedTurns +
      (∑ W ∈ q.isolates J, A.rescuedFee W) := by
  have price := A.shared_account (E:=q.marked J \ q.isolates J) (F:=J ∩ q.ordinary)
    hx hq many Subset.rfl Subset.rfl
    (fun _ _ _ hu ho => mem_inter.mpr ⟨(mem_usable.mp hu).1,ho⟩) (fun _ hu => (A.reverse hu).owner)
  have turns := A.end_turns (E:=q.marked J \ q.isolates J) hx hq Subset.rfl
  rw [endHeight,lossReserve,q.hard_eq M.path.rel,blockLosses]
  linarith only [price,turns,A.marked_far zero hx hq]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.high_end_bonus
