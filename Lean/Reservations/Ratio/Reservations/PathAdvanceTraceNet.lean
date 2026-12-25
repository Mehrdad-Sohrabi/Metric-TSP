import Reservations.PathAdvanceTraceRates

/-!
# The combined tariff for all referrals and stops

The proof uses the unrounded isolate reserve R−1. Rounding it down
would leave a spurious error proportional to the number of isolates.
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

theorem trace_rates (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + M.freeLoss + (∑ V ∈ J \ q.isolates J, unitVa x V) +
      (∑ W ∈ q.isolates J, M.traceFees W) + 0.514*(q.spare H J:ℝ) +
      1.028*(((q.heavyClasses H J).card:ℝ)-1) := by
  have ht := q.classes_bound M.path.rel.1 M.path.base (q.relevant_two M.path.rel)
  have hk := q.classes_positive M.path.rel.2.1 H
  have stops := (Nat.cast_le (α:=ℝ)).mpr (M.visible_count.trans M.path.referral_count)
  have miss := (Nat.cast_le (α:=ℝ)).mpr M.exception_count
  rw [Nat.cast_sum] at miss
  rw [zero,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_sub hk] at miss stops
  push_cast at miss stops
  unfold spare
  push_cast
  linarith only [miss,stops,M.exceptional_bill hx hq,M.claim_bill zero hx hq]

end BranchBatch
open Paths.Polygon.Problem (ρ)

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

theorem trace_ledger (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) :
    P.localGap A G J + qE*q.hardLoss J + B.completionCap J + ((Column.R:ℝ)-1)*((q.isolates J).card:ℝ) +
      1.160*(q.spare (B.heavy J) J:ℝ) +
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      (1+Paths.Global.T)*M.freeLoss + q.bridgeCreditAt J + q.directBudget J ≤
        (∑ U ∈ M.owners, M.rate U) + q.allMarks J := by
  have hj := M.path.rel
  have hb := (mem_filter.mp hj.1).1
  have hd : ((P.discounted J).card:ℝ) + 1 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) :=
    by exact_mod_cast P.discount_count hs hj.1 hj.2.1
  have h₀ := min_le_left (P.openCost A G J) (P.countCost A J)
  conv_rhs at h₀ =>
    rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,
      q.rank_decomposition (B.heavy J) hj]
  have positive : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj.1 (B.basis J hb) (q.relevant_two hj))
  have extra : 0 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast q.classes_positive hj.2.1 (B.heavy J))
  have ht := P.branch_premium A G M hx hq
  rw [RegionalDirections.unused,TestBill.net] at ht
  have h₁ : B.prescribedLoss J + M.freeLoss ≤ P.baseBill A G J + q.hardLoss J +
      ∑ U ∈ M.owners, M.due U := by
    rw [baseBill,RegionalDirections.blockBill,dite_eq_left hj.1]
    exact M.ledger (A.blocks J hj.1) G hx hq (hsat J hj.1)
  rw [baseBill] at h₁
  rw [localGap,ite_eq_left hj.2,blockNet,RegionalDirections.unused,TestBill.net]
  rw [allMarks]
  simp only [BranchBatch.rate,← mul_sum,markValue]
  linarith only [h₀,ht,mul_le_mul_of_nonneg_left h₁ tariff_values.2.1,
    B.refund_nn hb,q.pressureCredit_nn J,

    mul_nonneg qe_nonneg (q.hard_nn hx J),mul_le_mul_of_nonneg_left hd tariff_values.1,
    mul_le_mul_of_nonneg_right missed_rates.2.1 positive,
    mul_le_mul_of_nonneg_right missed_rates.2.2.1 extra]


theorem trace_net (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hs : S.Ordinary) (hsat : A.Saturated) :
    P.localGap A G J + B.completionCap J + q.directBudget J +
      (∑ W ∈ q.isolates J, unitVa x W) + 0.646*(q.spare (B.heavy J) J:ℝ) +
      0.176*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) ≤
        (∑ W ∈ q.isolates J, M.traceFees W) + q.allMarks J := by
  have all : (∑ V ∈ J \ q.isolates J, unitVa x V) + (∑ W ∈ q.isolates J, unitVa x W) =
      q.bridgeCreditAt J := by
    rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from ⟨M.path.rel,zero⟩)]
    exact sum_sdiff ((filter_subset _ _).trans (q.terminal_sub J))
  linarith only [all,P.trace_ledger A G M hx hq hs hsat,M.trace_rates zero hx hq,
    mul_nonneg qe_nonneg (q.hard_nn hx J),mul_nonneg MissBatch.rate_constants.2.2.2 (M.free_nn hx)]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.trace_net
