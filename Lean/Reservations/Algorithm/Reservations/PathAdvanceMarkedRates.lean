import Reservations.PathAdvanceMarkedSlack

/-! # Marked ends and mixed single claims on one trace plan -/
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

private theorem precise_exceptions (M : q.BranchBatch H T J)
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

theorem marked_singles (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.traceSingles, M.traceRate U) + A.lossReserve + A.turnSlack ≤
      (M.traceSingles.card:ℝ)*((Column.R:ℝ)-1) + (A.skipped.card:ℝ)*0.00955 +
      qE*q.hardLoss J + (1+Paths.Global.T)*M.freeLoss +
      (∑ V ∈ J \ q.isolates J, unitVa x V) +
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
  unfold skipped lossReserve
  linarith only [f,r,sum_sdiff (f:=M.traceRate) sub,B.far_total zero hx,
    mul_le_mul_of_nonneg_left (A.coverage hx) betaFacts.2.1,
    mul_le_mul_of_nonneg_left (B.coverage hx) betaFacts.2.1,
    mul_le_mul_of_nonneg_right free (M.free_nn hx),
    congrArg (fun z : ℝ => z*((Column.R:ℝ)-1)) count]

theorem marked_claims (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.claimants, M.traceRate U) + A.lossReserve + A.turnSlack ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + (A.skipped.card:ℝ)*0.00955 +
      qE*q.hardLoss J + (1+Paths.Global.T)*M.freeLoss + (∑ V ∈ J \ q.isolates J, unitVa x V) +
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
  have s := A.marked_singles zero hx hq
  rw [← sum_sdiff M.simple_sub,← traceDoubles,combined_sum,
    ← sum_inter_add_sum_sdiff M.simpleClaims M.visibleStops]
  unfold traceSingles at s ⊢
  linarith only [h,s,sub,doubles,congrArg (fun z : ℝ => z*((Column.R:ℝ)-1)) count,
    mul_le_mul_of_nonneg_right total betaFacts.2.2.2.2.2.2.2.1]

theorem marked_rates (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) + A.lossReserve + A.unusedTurns ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + qE*q.hardLoss J +
      (1+Paths.Global.T)*M.freeLoss + (∑ V ∈ J \ q.isolates J, unitVa x V) +
      (∑ W ∈ q.isolates J, A.combined W) + 0.54039*(q.spare H J:ℝ) +
      1.08078*(((q.heavyClasses H J).card:ℝ)-1) + 0.0191 := by
  have ht := q.classes_bound M.path.rel.1 M.path.base (q.relevant_two M.path.rel)
  have hk := q.classes_positive M.path.rel.2.1 H
  have stops := (Nat.cast_le (α:=ℝ)).mpr (M.visible_count.trans M.path.referral_count)
  have miss := (Nat.cast_le (α:=ℝ)).mpr M.exception_count
  rw [Nat.cast_sum] at miss
  rw [zero,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_sub hk] at miss stops
  push_cast at miss stops
  rw [unusedTurns,twoTerminals,card_sdiff_of_subset
    (show q.isolates J ⊆ q.terminals J from filter_subset _ _),Nat.cast_sub (by omega)]
  unfold spare
  push_cast
  linarith only [miss,stops,precise_exceptions M hx hq,A.marked_claims zero hx hq]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.marked_rates
