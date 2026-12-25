import Reservations.PathAdvanceTracePressure

/-!
# Paying the clipped charges and marks from a common forest

The same maximizing attachment supports the single and double prices.
Charged marked isolates leave an extra credit of one fifth.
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

def unmetPlus (M : q.BranchBatch H T J) (W) :=
  ∀ V ∈ J ∩ q.ordinary, min 1 (q.bond q.F V W) + unitVa x W < M.traceFees W

theorem unmet_of_plus (M : q.BranchBatch H T J) (hx : x ∈ subtourLP n)
    (wi : W ∈ q.isolates J) (h : M.unmetPlus W) : M.unmet W := by
  have hn := q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1
    (mem_sdiff.mp (mem_filter.mp wi).1).1)
  exact fun V hv => lt_of_le_of_lt (le_add_of_nonneg_right hn) (h V hv)

variable {B : q.BlockTrees} (N : q.BranchBatch (B.heavy J) T J)

theorem trace_marked (paid : ∀ W ∈ q.isolates J, ¬N.unmetPlus W)
    (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ W ∈ q.isolates J, N.traceFees W) + q.allMarks J +
      0.200*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
    B.completionCap J + q.directBudget J + (∑ W ∈ q.isolates J, unitVa x W) + 0.365*(((q.marked J \ q.isolates J).card):ℝ) := by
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
      ∑ W ∈ q.isolates J, (min 1 (q.bond q.F (p W) W) + unitVa x W) := by
    refine sum_le_sum fun W hw => ?_
    by_contra! fail
    apply paid W hw
    exact fun V hv => lt_of_le_of_lt (add_le_add (min_le_min le_rfl (top W V hv)) le_rfl) fail
  rw [sum_add_distrib] at star
  linarith only [star,saved,MissBatch.Intervals.turnMark_total (q:=q) (J:=J),
    nonisolate_marks hx hq hj.1]

end BranchBatch

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

def traceRoom (_P : PriceRun S B) (J : Finset (Piece n)) : ℝ :=
  0.646*(q.spare (B.heavy J) J:ℝ) + 0.176*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
    0.200*(((q.isolates J ∩ q.marked J).card):ℝ) -
    0.365*(((q.marked J \ q.isolates J).card):ℝ)

theorem trace_obstruction (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hs : S.Ordinary) (hsat : A.Saturated)
    (cost : 0 < P.localGap A G J + P.traceRoom J) :
    ∃ W ∈ q.isolates J, M.unmetPlus W ∧
      ((∃ U, M.Pressed U W) ∨ 4 ≤ (M.traceSenders W).card ∨
        ((M.traceSenders W).card = 3 ∧ ∃ U ∈ M.traceDoubles,
          W ∈ q.pendantSet (B.heavy J) (q.portion P.tree J) J U)) := by
  by_cases some : ∃ W ∈ q.isolates J, M.unmetPlus W
  · obtain ⟨W,hw,h⟩ := some
    exact ⟨W,hw,h,M.pressure_or_crowd hx hw (M.unmet_of_plus hx hw h)⟩
  push Not at some
  unfold traceRoom at cost
  linarith only [cost,P.trace_net A G M zero hx hq hs hsat,M.trace_marked some hx hq]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.trace_obstruction
