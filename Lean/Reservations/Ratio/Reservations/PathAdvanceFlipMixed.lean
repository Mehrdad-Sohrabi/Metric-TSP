import Reservations.PathAdvanceFlipCount

/-!
# Averaging the two orientations

Backward estimates are only needed at ordinary, non-stopped tips.
All other turns pay one fifth of a single residual cap. The available
incidence and loss reserves absorb both directions together.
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
open Paths.Price (eps)
open MissBatch (betaFacts)

theorem skipped_bill (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ A.skipped, M.traceRate U) ≤
      (A.skipped.card:ℝ)*((Column.R:ℝ)-1) + (A.skipped.card:ℝ)*0.048 := by
  have each (U) (hu : U ∈ A.skipped) : M.traceRate U ≤ ((Column.R:ℝ)-1) + 0.048 :=
    (mul_le_mul_of_nonneg_left (M.single_cap hx hq
      (mem_sdiff.mp (mem_sdiff.mp hu).1).1) tariff_values.2.1).trans MissBatch.rate_constants.1
  have h := sum_le_sum each
  rwa [sum_const,nsmul_eq_mul,mul_add] at h

theorem other_bill (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.traceSingles, M.traceRate U) ≤
      (M.traceSingles.card:ℝ)*((Column.R:ℝ)-1) + (A.skipped.card:ℝ)*0.048 +
      (Paths.Price.bp:ℝ)*(2*q.hardLoss J + 2*M.freeLoss) +
      (∑ V ∈ J \ q.isolates J, unitVa x V) + ∑ U ∈ A.reversals, M.singleFees (A.peer U) := by
  obtain ⟨B⟩ := A.has_return
  have b := B.ordinary_sum zero hx hq
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at b
  have sub : A.reversals ⊆ M.traceSingles := filter_subset _ _
  have count := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card sub)
  rw [Nat.cast_add] at count
  have skip := A.skipped_bill hx hq
  rw [← sum_sdiff sub,← count]
  unfold skipped at skip ⊢
  linarith only [skip,b]

theorem fee_sum :
    (∑ W ∈ q.isolates J, ∑ U ∈ M.traceSingles, A.fee U W) =
      0.8*(∑ U ∈ M.traceSingles, M.singleFees U) +
      0.2*(∑ U ∈ A.reversals, M.singleFees (A.peer U)) := by
  have sub : A.reversals ⊆ M.traceSingles := filter_subset _ _
  simp only [fee,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,← mul_sum]
  unfold singleFees
  rw [sum_comm (s:=q.isolates J) (t:=M.traceSingles),
    sum_comm (s:=q.isolates J) (t:=A.reversals)]

theorem mixed_singles (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.traceSingles, M.traceRate U) ≤
      (M.traceSingles.card:ℝ)*((Column.R:ℝ)-1) + (A.skipped.card:ℝ)*0.0096 +
      qE*q.hardLoss J + (1+Paths.Global.T)*M.freeLoss +
      (∑ V ∈ J \ q.isolates J, unitVa x V) +
      ∑ W ∈ q.isolates J, ∑ U ∈ M.traceSingles, A.fee U W := by
  rw [A.fee_sum]
  have h₁ := MissBatch.Intervals.turn_allowances.1
  have h₃ : 0.8 + 0.4*(Paths.Price.bp:ℝ) ≤ 1 + Paths.Global.T := by
    linarith only [MissBatch.Intervals.turn_allowances.2.1,betaFacts.2.1]
  linarith only [M.trace_bill zero hx hq,A.other_bill zero hx hq,
    mul_le_mul_of_nonneg_right h₁ (q.hard_nn hx J),
    mul_le_mul_of_nonneg_right h₃ (M.free_nn hx)]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.mixed_singles
