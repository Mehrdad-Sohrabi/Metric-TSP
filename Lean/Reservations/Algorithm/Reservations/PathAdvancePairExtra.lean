import Reservations.PathAdvancePairTurns
import Reservations.PathAdvancePairForest

/-! # Adjacent claims can spend an additional fifth on their own isolate -/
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
open MissBatch (solo solo_nn betaFacts)

theorem adjacent_cap (hv : V ∈ A.reversals)
    (hu : A.peer V ∈ M.traceSingles) (wi : W ∈ q.isolates J)
    {z : ℝ} (nn : 0 ≤ z) (top : ∀ P ∈ J ∩ q.ordinary, q.bond q.F P W ≤ z) :
    A.combined W + 0.2*solo (q.bond q.F (A.peer V) W) ≤ mixedDebt z := by
  by_cases h : W ∈ q.neighbors (A.peer V)
  · have no := A.no_double_target hv hu wi h
    rw [combined,A.fee_total wi,sum_eq_zero (f:=fun D => M.doubleFee D W)
      (fun D hd => ite_eq_right (no D hd)),add_zero]
    have lim : ((A.contributors W).card:ℝ) ≤ 3 := by exact_mod_cast A.contributor_limit wi
    have bill := sum_le_sum (s:=A.contributors W) fun _ hi => (A.fee_upper wi hi nn top).1
    rw [sum_const,nsmul_eq_mul] at bill
    have own : solo (q.bond q.F (A.peer V) W) ≤ solo z :=
      min_le_min le_rfl (mul_le_mul_of_nonneg_left (top _ (A.reverse hv).owner) betaFacts.2.1)
    have upper : 3.4*solo z ≤ mixedDebt z := by
      refine le_min ?_ (MissBatch.many_solos nn)
      have bound : solo z ≤ (Paths.Price.eps:ℝ) := min_le_left _ _
      norm_num [Paths.Price.eps] at bound
      linarith only [bound]
    linarith only [upper,bill,mul_le_mul_of_nonneg_right lim (solo_nn nn),solo_nn nn,own]
  rw [A.absent wi h,mul_zero,add_zero]
  exact le_min (A.combined_cap wi nn top) (A.combined_peak wi nn top)

variable {B : q.BlockTrees} {N : q.BranchBatch (B.heavy J) T J} (C : N.TracePlan)

theorem pair_extra (hx : x ∈ subtourLP n) (hq : q.Full)
    (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (ha : q.spare (B.heavy J) J = 0) (hk : (q.heavyClasses (B.heavy J) J).card = 2)
    (empty : q.isolates J ∩ q.marked J = ∅)
    (hv : V ∈ C.reversals) (hu : C.peer V ∈ C.skipped)
    (tight : C.unusedTurns < 0.00955) :
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J + 0.00955 ≤
    B.completionCap J + q.directBudget J + 0.2295 + 0.038*q.endHeight J + C.unusedTurns := by
  have h := C.pair_forest hx hq many ha hk (fun W => 0.2*solo (q.bond q.F (C.peer V) W))
    fun _ hw _ nn top => C.adjacent_cap hv (mem_sdiff.mp hu).1 (mem_sdiff.mp hw).1 nn top
  have clear : q.isolates J \ q.marked J = q.isolates J :=
    sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr empty)
  rw [empty,sum_empty,clear,←mul_sum] at h
  have p := C.adjacent_payment hx hq tight hv hu
  unfold singleFees at p
  linarith only [h,p]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.pair_extra
