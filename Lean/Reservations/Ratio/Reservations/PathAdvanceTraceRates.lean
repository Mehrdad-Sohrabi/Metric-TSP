import Reservations.PathAdvanceTracePaired

/-!
# Combining the single and double bills

The untraced cost is split into a payment for exceptional links and
a smaller payment per stopped simple claim. Both counts were injected
into the same set of referral labels, with different tariffs.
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
open MissBatch (betaFacts solo)
variable (M : q.BranchBatch H T J)

def traceFees (W) :=
  (∑ U ∈ M.traceSingles, solo (q.bond q.F U W)) +
    ∑ U ∈ M.traceDoubles, M.doubleFee U W

theorem exceptional_bill (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) ≤
      0.209*(∑ U ∈ M.owners, ((M.exceptional U).card:ℝ)) +
      ∑ U ∈ M.claimants, M.traceRate U := by
  have each (U) (hu : U ∈ M.owners) : M.rate U ≤ 0.209*((M.exceptional U).card:ℝ) +
      (if U ∈ M.claimants then M.traceRate U else 0) := by
    have base : M.rate U ≤ 0.209*((M.exceptional U).card:ℝ) + M.traceRate U := by
      have h := mul_le_mul_of_nonneg_right missed_rates.1 (Nat.cast_nonneg (α:=ℝ) (M.exceptional U).card)
      unfold untestedRate at h
      unfold rate traceRate traceDue
      linarith only [h]
    by_cases hc : U ∈ M.claimants
    · rwa [ite_eq_left hc]
    have eq : M.exceptional U = M.fiber U := by
      refine Subset.antisymm (filter_subset _ _) fun e he => ?_
      exact mem_filter.mpr ⟨he,fun h => hc (mem_filter.mpr ⟨hu,e,he,h⟩)⟩
    have no : M.traceRate U ≤ 0 := by
      rw [traceRate,traceDue,eq]
      exact mul_nonpos_of_nonneg_of_nonpos tariff_values.2.1 (sub_nonpos.mpr (M.rough hx hq U))
    rw [ite_eq_right hc]
    exact base.trans (add_le_add le_rfl no)
  have h := sum_le_sum each
  have sub : M.claimants ⊆ M.owners := filter_subset _ _
  rwa [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at h

theorem simple_bill (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.simpleClaims, M.traceRate U) ≤
      (M.simpleClaims.card:ℝ)*((Column.R:ℝ)-1) + M.freeLoss + (∑ V ∈ J \ q.isolates J, unitVa x V) +
      (∑ U ∈ M.traceSingles, M.singleFees U) + 0.048*(M.visibleStops.card:ℝ) := by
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
  have old := M.trace_bill zero hx hq
  rw [← sum_inter_add_sum_sdiff M.simpleClaims M.visibleStops]
  unfold traceSingles at old ⊢
  linarith only [h,old,sub,congrArg (fun z : ℝ => z*((Column.R:ℝ)-1)) count]

theorem traceFees_sum :
    (∑ W ∈ q.isolates J, M.traceFees W) =
      (∑ U ∈ M.traceSingles, M.singleFees U) +
        ∑ U ∈ M.traceDoubles, ∑ W ∈ q.isolates J, M.doubleFee U W := by
  unfold traceFees singleFees
  rw [sum_add_distrib]
  apply congrArg₂ (fun a b : ℝ => a + b) <;> rw [sum_comm]

theorem claim_bill (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.claimants, M.traceRate U) ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + M.freeLoss + (∑ V ∈ J \ q.isolates J, unitVa x V) +
      (∑ W ∈ q.isolates J, M.traceFees W) + 0.048*(M.visibleStops.card:ℝ) := by
  have h := sum_le_sum (s:=M.traceDoubles) fun _ hu => M.double_bill hx hq hu
  rw [sum_add_distrib,← sum_mul] at h
  have s := M.simple_bill zero hx hq
  have count := (Nat.cast_le (α:=ℝ)).mpr M.charge_count
  rw [Nat.cast_add,Nat.cast_sum] at count
  rw [← sum_sdiff M.simple_sub,← traceDoubles,traceFees_sum]
  linarith only [h,s,mul_le_mul_of_nonneg_right count betaFacts.2.2.2.2.2.2.2.1]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.claim_bill
