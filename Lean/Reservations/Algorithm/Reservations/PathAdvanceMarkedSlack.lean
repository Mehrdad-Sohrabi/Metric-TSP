import Reservations.PathAdvanceMarkedReserve

/-! # Exact unused charges in a mixed trace -/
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
open MissBatch (betaFacts)

def lossReserve := qE*q.hardLoss J + 0.8*(∑ V ∈ J \ q.isolates J, unitVa x V) -
  (0.2*(Paths.Price.bp:ℝ)*(∑ U ∈ A.reversals, q.loss (A.peer U)) +
   0.8*(∑ U ∈ M.traceSingles, A.cost U))

def turnSlack := 0.8*(∑ U ∈ M.traceSingles, max 0 (((Column.R:ℝ)-1)-M.traceRate U)) +
  0.2*(∑ U ∈ A.skipped, (((Column.R:ℝ)-1)+0.04775-M.traceRate U))

def unusedTurns := A.turnSlack +
  0.00955*(((q.twoTerminals J).card:ℝ) + M.visibleStops.card - A.skipped.card)

theorem loss_reserve (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    0.038*q.endHeight J ≤ A.lossReserve := by
  unfold lossReserve
  linarith only [A.marked_allowance zero hx hq]

theorem precise_single (hx : x ∈ subtourLP n) (hq : q.Full)
    (hu : U ∈ M.simpleClaims) :
    M.traceRate U ≤ ((Column.R:ℝ)-1)+0.04775 := by
  have h := mul_le_mul_of_nonneg_left (M.single_cap hx hq hu) tariff_values.2.1
  rw [betaFacts.2.2.2.2.2.2.1] at h
  exact h.trans (add_le_add le_rfl (by norm_num [Paths.Price.eps]))

theorem skipped_nonneg (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ A.skipped) :
    0 ≤ ((Column.R:ℝ)-1)+0.04775-M.traceRate U :=
  sub_nonneg.mpr (precise_single hx hq (mem_sdiff.mp (mem_sdiff.mp hu).1).1)

theorem turn_slack_nn (hx : x ∈ subtourLP n) (hq : q.Full) : 0 ≤ A.turnSlack :=
  add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => le_max_left _ _))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ h => A.skipped_nonneg hx hq h))

theorem turn_slack_le : A.turnSlack ≤ A.unusedTurns := by
  have h := (Nat.cast_le (α:=ℝ)).mpr A.skipped_count
  rw [Nat.cast_add] at h
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.mpr h))

theorem unused_nn (hx : x ∈ subtourLP n) (hq : q.Full) : 0 ≤ A.unusedTurns :=
  (A.turn_slack_nn hx hq).trans A.turn_slack_le

theorem spread_slack (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.traceSingles) :
    M.traceRate U + max 0 (((Column.R:ℝ)-1)-M.traceRate U) ≤
      ((Column.R:ℝ)-1) + (Paths.Price.bp:ℝ)*(∑ V ∈ A.inside U, q.loss V) +
      A.cost U + M.singleFees U := by
  rw [add_max,add_zero]
  refine max_le (A.spread hx hq hu) ?_
  have nn : 0 ≤ ∑ V ∈ A.inside U, q.loss V :=
    sum_nonneg fun _ h => q.loss_nn hx (q.ordinary_final (mem_inter.mp ((A.segment U hu).inside h)).2)
  have far : 0 ≤ A.cost U := le_min betaFacts.1
    (mul_nonneg (by norm_num [Paths.Price.eps,Column.f]) (le_max_left _ _))
  have fees : 0 ≤ M.singleFees U :=
    sum_nonneg fun _ _ => MissBatch.solo_nn (q.bond_nn hx ..)
  linarith only [mul_nonneg betaFacts.2.1 nn,far,fees]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.spread_slack
