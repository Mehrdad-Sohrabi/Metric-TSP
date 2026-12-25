import Reservations.PathAdvanceTraceRebate

/-!
# Residual budget of all tight leaves

The isolate allocation is already exhausted at a tight leaf. Its
remaining shortfall is at most 0.019071. Marked leaves pay this out
of their separate one-fifth credit.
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

def tightLeaves := (q.isolates J).filter fun W => M.unmetPlus W ∧ W ∉ q.marked J

theorem tight_bound (hx : x ∈ subtourLP n) (wi : W ∈ q.isolates J) :
    ∃ U ∈ J ∩ q.ordinary, M.traceFees W ≤ min 1 (q.bond q.F U W) + unitVa x W +
      (if W ∈ q.marked J then 0.02 else 0) + (if W ∈ M.tightLeaves then 0.019071 else 0) := by
  have non : 0 ≤ (if W ∈ q.marked J then (0.02:ℝ) else 0) := by split <;> norm_num
  by_cases h : M.unmetPlus W
  · obtain ⟨U,u⟩ := M.pressure hx wi (M.unmet_of_plus hx wi h)
    have fee := u.tight_charge.2.1
    have upper := (u.short_bounds hx h).1 U u.regular
    have credit := q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1
      (mem_erase.mp u.terminal_mem).2)
    refine ⟨U,u.regular,?_⟩
    rw [min_eq_right (upper.le.trans (by norm_num))]
    by_cases marked : W ∈ q.marked J
    · have no : W ∉ M.tightLeaves := fun hh => (mem_filter.mp hh).2.2 marked
      rw [ite_eq_left marked,ite_eq_right no]
      linarith only [fee,credit]
    rw [ite_eq_left (show W ∈ M.tightLeaves from mem_filter.mpr ⟨wi,h,marked⟩)]
    linarith only [fee,credit,non]
  have no : W ∉ M.tightLeaves := fun hh => h (mem_filter.mp hh).2.1
  unfold unmetPlus at h
  push Not at h
  obtain ⟨U,hu,pay⟩ := h
  refine ⟨U,hu,?_⟩
  rw [ite_eq_right no,add_zero]
  exact pay.trans (le_add_of_nonneg_right non)

variable {B : q.BlockTrees} (N : q.BranchBatch (B.heavy J) T J)

theorem tight_forest (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ W ∈ q.isolates J, N.traceFees W) + q.allMarks J +
      0.18*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
    B.completionCap J + q.directBudget J + (∑ W ∈ q.isolates J, unitVa x W) +
      0.365*(((q.marked J \ q.isolates J).card):ℝ) + (N.tightLeaves.card:ℝ)*0.019071 := by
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
  have star : (∑ W ∈ q.isolates J, N.traceFees W) ≤
      ∑ W ∈ q.isolates J, (min 1 (q.bond q.F (p W) W) + unitVa x W +
      (if W ∈ q.marked J then 0.02 else 0) + (if W ∈ N.tightLeaves then 0.019071 else 0)) := by
    refine sum_le_sum fun W hw => ?_
    obtain ⟨U,hu,fee⟩ := N.tight_bound hx hw
    exact fee.trans (add_le_add (add_le_add (add_le_add
      (min_le_min le_rfl (top W U hu)) le_rfl) le_rfl) le_rfl)
  have sub : N.tightLeaves ⊆ q.isolates J := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    sum_const,nsmul_eq_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,nsmul_eq_mul] at star
  linarith only [star,saved,MissBatch.Intervals.turnMark_total (q:=q) (J:=J),
    nonisolate_marks hx hq hj.1]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.tight_forest
