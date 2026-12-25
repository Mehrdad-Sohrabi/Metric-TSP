import Reservations.PathAdvanceFlipRates

/-!
# Paying both orientations from a single completion

The cost of stopped turns is included with its exact coefficient.
The unmarked heavy forest still has a strict surplus except for a
single straight component with no spare terminal.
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

theorem sharp_mixed_rates (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + qE*q.hardLoss J +
      (1+Paths.Global.T)*M.freeLoss + (∑ V ∈ J \ q.isolates J, unitVa x V) +
      (∑ W ∈ q.isolates J, A.combined W) + 0.5428*(q.spare H J:ℝ) +
      1.0856*(((q.heavyClasses H J).card:ℝ)-1) + 0.0192 := by
  have ht := q.classes_bound M.path.rel.1 M.path.base (q.relevant_two M.path.rel)
  have hk := q.classes_positive M.path.rel.2.1 H
  have stops := (Nat.cast_le (α:=ℝ)).mpr (M.visible_count.trans M.path.referral_count)
  have miss := (Nat.cast_le (α:=ℝ)).mpr M.exception_count
  rw [Nat.cast_sum] at miss
  rw [zero,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_sub hk] at miss stops
  push_cast at miss stops
  have skip := (Nat.cast_le (α:=ℝ)).mpr A.skipped_count
  rw [twoTerminals,card_sdiff_of_subset (show q.isolates J ⊆ q.terminals J from filter_subset _ _),Nat.cast_add,
    Nat.cast_sub (by omega)] at skip
  unfold spare
  push_cast
  linarith only [skip,miss,stops,M.exceptional_bill hx hq,A.claim_bill zero hx hq]


theorem mixed_rates (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + qE*q.hardLoss J +
      (1+Paths.Global.T)*M.freeLoss + (∑ V ∈ J \ q.isolates J, unitVa x V) +
      (∑ W ∈ q.isolates J, A.combined W) + 0.562*(q.spare H J:ℝ) +
      1.124*(((q.heavyClasses H J).card:ℝ)-1) + 0.0192 := by
  have a : 0 ≤ (q.spare H J:ℝ) :=
    by exact_mod_cast q.spare_nn M.path.rel.1 M.path.base (q.relevant_two M.path.rel)
  have k : (1:ℝ) ≤ ((q.heavyClasses H J).card:ℝ) :=
    by exact_mod_cast q.classes_positive M.path.rel.2.1 H
  linarith only [a,k,A.sharp_mixed_rates zero hx hq]

variable {B : q.BlockTrees} {N : q.BranchBatch (B.heavy J) T J} (C : N.TracePlan)

theorem combined_forest (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J +
      0.200*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
    B.completionCap J + q.directBudget J + 0.365*(((q.marked J \ q.isolates J).card):ℝ) := by
  have hj := N.path.rel
  choose p hp top using fun W => exists_max_image (J ∩ q.ordinary)
    (fun U => q.bond q.F U W) hj.2.1
  have basis := N.path.base
  have f : TurnForest B J (q.isolates J) (B.heavy J) :=
    ⟨(mem_filter.mp hj.1).1,Subset.rfl,basis.sub.trans inter_subset_right,basis.acyclic,Subset.rfl,
      fun _ h _ => q.isolate_no_heavy hj.1 basis h⟩
  have saved := TurnForest.attach_all hj p hp hx hq f
  simp only [BlockTrees.turnCap,Finset.sdiff_self,sum_empty,zero_add,branchCharge,sum_add_distrib] at saved
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul] at saved
  have star : (∑ W ∈ q.isolates J, C.combined W) ≤
      ∑ W ∈ q.isolates J, min 1 (q.bond q.F (p W) W) :=
    sum_le_sum fun W hw => C.combined_peak hw (q.bond_nn hx ..) (top W)
  linarith only [star,saved,MissBatch.Intervals.turnMark_total (q:=q) (J:=J),
    nonisolate_marks hx hq hj.1]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.mixed_rates
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.combined_forest
