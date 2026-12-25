import Reservations.CloudCycleTrace
import Reservations.PathAdvanceMarkedRates
import Reservations.PathAdvanceCycleReferrals

/-!
# Mixed trace rates for every heavy cycle rank

The variable `offReserve` is the unused portion of the allowances
that remain after protecting the entire ordinary cycle interior.
-/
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

private theorem off_exceptions (M : q.BranchBatch H T J)
    (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) ≤
      0.20812*(∑ U ∈ M.owners, ((M.exceptional U).card:ℝ)) +
      ∑ U ∈ M.claimants, M.traceRate U := by
  have limit : (1+Paths.Global.T)*(Column.f:ℝ) ≤ 0.20812 := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.f,Column.v,Column.zeta,Column.mu,Column.rho]
  have each (U) (hu : U ∈ M.owners) : M.rate U ≤ 0.20812*((M.exceptional U).card:ℝ) +
      (if U ∈ M.claimants then M.traceRate U else 0) := by
    have h := mul_le_mul_of_nonneg_right limit (Nat.cast_nonneg (α:=ℝ) (M.exceptional U).card)
    split
    · unfold rate traceRate traceDue
      linarith only [h]
    next no =>
      have eq : M.exceptional U = M.fiber U := by
        refine Subset.antisymm (filter_subset _ _) fun e he => ?_
        exact mem_filter.mpr ⟨he,fun c => no (mem_filter.mpr ⟨hu,e,he,c⟩)⟩
      rw [eq] at h ⊢
      unfold rate
      linarith only [h,mul_le_mul_of_nonneg_left (M.rough hx hq U) tariff_values.2.1]
  have h := sum_le_sum each
  have sub : M.claimants ⊆ M.owners := filter_subset _ _
  rwa [sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at h


def offReserve := qE*(q.hardLoss J - (q.circuit J).insideLoss) +
  0.8*(∑ V ∈ q.tracePool J, unitVa x V) -
  (0.2*(Paths.Price.bp:ℝ)*(∑ U ∈ A.reversals, q.loss (A.peer U)) +
   0.8*(∑ U ∈ M.traceSingles, A.cost U))

theorem off_reserve_nn (hx : x ∈ subtourLP n) : 0 ≤ A.offReserve := by
  unfold offReserve
  linarith only [A.off_far_total hx,
    mul_le_mul_of_nonneg_left (A.off_turn_loss hx) betaFacts.2.1,
    mul_le_mul_of_nonneg_right MissBatch.Intervals.turn_allowances.1 (M.outside_hard_nn hx)]

theorem outside_nn (M : q.BranchBatch H T J) (hx : x ∈ subtourLP n) :
    0 ≤ M.outsideLoss := sum_nonneg fun _ hv =>
  q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1).2)

theorem off_singles (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.traceSingles, M.traceRate U) + A.offReserve + A.turnSlack ≤
      (M.traceSingles.card:ℝ)*((Column.R:ℝ)-1) + (A.skipped.card:ℝ)*0.00955 +
      qE*(q.hardLoss J - (q.circuit J).insideLoss) + (1+Paths.Global.T)*M.outsideLoss +
      (∑ V ∈ q.tracePool J, unitVa x V) +
      ∑ W ∈ q.isolates J, ∑ U ∈ M.traceSingles, A.fee U W := by
  obtain ⟨B⟩ := A.has_return
  have f := sum_le_sum (s:=M.traceSingles) fun _ hu => A.spread_slack hx hq hu
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at f
  have r := sum_le_sum (s:=A.reversals) fun _ hu => B.spread hx hq hu
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    ←mul_sum,sum_add_distrib] at r
  have sub : A.reversals ⊆ M.traceSingles := filter_subset _ _
  have count := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card sub)
  rw [Nat.cast_add] at count
  have free : 2*(Paths.Price.bp:ℝ) ≤ 1+Paths.Global.T := by
    linarith only [MissBatch.Intervals.turn_allowances.2.1,betaFacts.2.2.1]
  rw [A.fee_sum,turnSlack,sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold skipped offReserve
  linarith only [f,r,sum_sdiff (f:=M.traceRate) sub,B.off_far_total hx,
    mul_le_mul_of_nonneg_left (A.off_coverage hx) betaFacts.2.1,
    mul_le_mul_of_nonneg_left (B.off_coverage hx) betaFacts.2.1,
    mul_le_mul_of_nonneg_right free (outside_nn M hx),
    congrArg (fun z : ℝ => z*((Column.R:ℝ)-1)) count]

theorem off_claims (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.claimants, M.traceRate U) + A.offReserve + A.turnSlack ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + (A.skipped.card:ℝ)*0.00955 +
      qE*(q.hardLoss J - (q.circuit J).insideLoss) + (1+Paths.Global.T)*M.outsideLoss + (∑ V ∈ q.tracePool J, unitVa x V) +
      (∑ W ∈ q.isolates J, A.combined W) + 0.04775*(M.visibleStops.card:ℝ) := by
  have h := sum_le_sum (s:=M.simpleClaims ∩ M.visibleStops) fun _ hu =>
    precise_single (M:=M) hx hq (mem_inter.mp hu).1
  rw [sum_const,nsmul_eq_mul] at h
  have count := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_inter M.simpleClaims M.visibleStops)
  rw [Nat.cast_add] at count
  have sub : ((M.simpleClaims ∩ M.visibleStops).card:ℝ) ≤ (M.visibleStops.card:ℝ) :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  have doubles := sum_le_sum (s:=M.traceDoubles) fun _ hu => M.double_bill hx hq hu
  rw [sum_add_distrib,←sum_mul] at doubles
  have total := (Nat.cast_le (α:=ℝ)).mpr M.charge_count
  rw [Nat.cast_add,Nat.cast_sum] at total
  have s := A.off_singles hx hq
  rw [← sum_sdiff M.simple_sub,← traceDoubles,combined_sum,
    ← sum_inter_add_sum_sdiff M.simpleClaims M.visibleStops]
  unfold traceSingles at s ⊢
  linarith only [h,s,sub,doubles,congrArg (fun z : ℝ => z*((Column.R:ℝ)-1)) count,
    mul_le_mul_of_nonneg_right total betaFacts.2.2.2.2.2.2.2.1]


theorem off_rates (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) + A.offReserve + A.unusedTurns ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) +
      qE*(q.hardLoss J - (q.circuit J).insideLoss) +
      (1+Paths.Global.T)*M.outsideLoss + (∑ V ∈ q.tracePool J, unitVa x V) +
      (∑ W ∈ q.isolates J, A.combined W) + 0.00955*((q.twoTerminals J).card:ℝ) +
      0.0573*(M.visibleStops.card:ℝ) +
      0.20812*(∑ U ∈ M.owners, ((M.exceptional U).card:ℝ)) := by
  rw [unusedTurns]
  linarith only [off_exceptions M hx hq,A.off_claims hx hq]

theorem off_all_rates (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) + A.offReserve + A.unusedTurns ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) +
      qE*(q.hardLoss J - (q.circuit J).insideLoss) +
      (1+Paths.Global.T)*M.outsideLoss + (∑ V ∈ q.tracePool J, unitVa x V) +
      (∑ W ∈ q.isolates J, A.combined W) + 0.54039*(q.spare H J:ℝ) +
      1.08078*(((q.heavyClasses H J).card:ℝ)-1) + 0.0191 +
      0.26542*(2*((q.heavyClasses H J).card:ℝ) + (q.cycles J:ℝ)) := by
  have ht := q.classes_bound M.path.rel.1 M.path.base (q.relevant_two M.path.rel)
  have hk := q.classes_positive M.path.rel.2.1 H
  have stops := (Nat.cast_le (α:=ℝ)).mpr (M.visible_count.trans M.path.all_referrals)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hk,
    Nat.cast_sub (by omega : 2*(q.heavyClasses H J).card ≤
      (q.terminals J).card-(q.isolates J).card),
    Nat.cast_sub (by omega : (q.isolates J).card ≤ (q.terminals J).card)] at stops
  have rates := A.off_rates hx hq
  have miss := M.all_exception_rates
  rw [twoTerminals,card_sdiff_of_subset
    (show q.isolates J ⊆ q.terminals J from filter_subset _ _),Nat.cast_sub (by omega)] at rates
  unfold spare at miss ⊢
  push_cast at miss stops ⊢
  linarith only [miss,stops,rates]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.off_all_rates
