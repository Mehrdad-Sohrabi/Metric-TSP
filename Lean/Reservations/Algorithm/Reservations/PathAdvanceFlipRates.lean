import Reservations.PathAdvanceFlipMixed

/-!
# Combining mixed simple claims and clipped double claims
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
open MissBatch (betaFacts solo)
theorem simple_bill (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.simpleClaims, M.traceRate U) ≤
      (M.simpleClaims.card:ℝ)*((Column.R:ℝ)-1) + (A.skipped.card:ℝ)*0.0096 +
      qE*q.hardLoss J + (1+Paths.Global.T)*M.freeLoss + (∑ V ∈ J \ q.isolates J, unitVa x V) +
      (∑ W ∈ q.isolates J, ∑ U ∈ M.traceSingles, A.fee U W) + 0.048*(M.visibleStops.card:ℝ) := by
  have small : (Paths.Price.eps:ℝ) ≤ 0.048 := by norm_num [Paths.Price.eps]
  have each (U) (hu : U ∈ M.simpleClaims ∩ M.visibleStops) :
      M.traceRate U ≤ ((Column.R:ℝ)-1) + 0.048 := by
    refine (mul_le_mul_of_nonneg_left (M.single_cap hx hq (mem_inter.mp hu).1)
      tariff_values.2.1).trans ?_
    rw [betaFacts.2.2.2.2.2.2.1]
    exact add_le_add le_rfl small
  have h := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at h
  have count := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_inter M.simpleClaims M.visibleStops)
  rw [Nat.cast_add] at count
  have sub : ((M.simpleClaims ∩ M.visibleStops).card:ℝ) ≤ (M.visibleStops.card:ℝ) :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  have old := A.mixed_singles zero hx hq
  rw [← sum_inter_add_sum_sdiff M.simpleClaims M.visibleStops]
  unfold traceSingles at old ⊢
  linarith only [h,old,sub,congrArg (fun z : ℝ => z*((Column.R:ℝ)-1)) count]

theorem combined_sum :
    (∑ W ∈ q.isolates J, A.combined W) =
      (∑ W ∈ q.isolates J, ∑ U ∈ M.traceSingles, A.fee U W) +
        ∑ U ∈ M.traceDoubles, ∑ W ∈ q.isolates J, M.doubleFee U W := by
  unfold combined
  rw [sum_add_distrib,sum_comm (s:=q.isolates J) (t:=M.traceDoubles)]

theorem claim_bill (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.claimants, M.traceRate U) ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + (A.skipped.card:ℝ)*0.0096 +
      qE*q.hardLoss J + (1+Paths.Global.T)*M.freeLoss + (∑ V ∈ J \ q.isolates J, unitVa x V) +
      (∑ W ∈ q.isolates J, A.combined W) + 0.048*(M.visibleStops.card:ℝ) := by
  have h := sum_le_sum (s:=M.traceDoubles) fun _ hu => M.double_bill hx hq hu
  rw [sum_add_distrib,← sum_mul] at h
  have s := A.simple_bill zero hx hq
  have count := (Nat.cast_le (α:=ℝ)).mpr M.charge_count
  rw [Nat.cast_add,Nat.cast_sum] at count
  rw [← sum_sdiff M.simple_sub,← traceDoubles,combined_sum]
  linarith only [h,s,mul_le_mul_of_nonneg_right count betaFacts.2.2.2.2.2.2.2.1]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.claim_bill
