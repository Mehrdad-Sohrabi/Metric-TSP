import Reservations.PathAdvanceFlipCrowd

/-!
# The mixed isolate fee fits the largest ordinary bond

With three single contributors, their three clipped fees suffice.
When a double owns this isolate, the two other contributors each
use at most 80 percent of one clipped fee. The same maximum bond
then covers the double and both single charges together.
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
open MissBatch (solo paired betaFacts many_solos double_solos solo_nn)

def fee (U W) := 0.8*solo (q.bond q.F U W) +
  if U ∈ A.reversals then 0.2*solo (q.bond q.F (A.peer U) W) else 0

def combined (W) := (∑ U ∈ M.traceSingles, A.fee U W) +
  ∑ V ∈ M.traceDoubles, M.doubleFee V W

include A in
theorem absent (wi : W ∈ q.isolates J) (no : W ∉ q.neighbors V) :
    solo (q.bond q.F V W) = 0 := by
  have bad : ¬(q.indexed q.F).Adj V W := fun h => no (mem_filter.mpr
    ⟨q.blocks.sub _ (mem_filter.mp M.path.rel.1).1 (mem_sdiff.mp (mem_filter.mp wi).1).1,
      q.indexed_le Subset.rfl h⟩)
  rw [solo,bond,ite_eq_right bad,mul_zero,min_eq_right betaFacts.1]

theorem fee_total (wi : W ∈ q.isolates J) :
    (∑ U ∈ M.traceSingles, A.fee U W) = ∑ U ∈ A.contributors W, A.fee U W := by
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro U hu no
  have no' : W ∉ q.neighbors U := fun h => no (mem_filter.mpr ⟨hu,.inl h⟩)
  rw [fee,A.absent wi no',mul_zero,zero_add]
  split
  next hr =>
    rw [A.absent wi (show W ∉ q.neighbors (A.peer U) from fun h =>
      no (mem_filter.mpr ⟨hu,.inr ⟨hr,h⟩⟩)),mul_zero]
  rfl

theorem fee_upper (wi : W ∈ q.isolates J) (hu : U ∈ A.contributors W)
    {z : ℝ} (nn : 0 ≤ z) (top : ∀ V ∈ J ∩ q.ordinary, q.bond q.F V W ≤ z) :
    A.fee U W ≤ solo z ∧
      (W ∉ q.pendantSet H T J U → A.fee U W ≤ 0.8*solo z) := by
  have us := (mem_filter.mp hu).1
  have upper (V) (hv : V ∈ J ∩ q.ordinary) : solo (q.bond q.F V W) ≤ solo z :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_left (top V hv) betaFacts.2.1)
  have a := upper U (A.picked us).owner
  have nn' := solo_nn nn
  rw [fee]
  split
  next hr =>
    have b := upper (A.peer U) (mem_inter.mpr
      ⟨(mem_sdiff.mp (A.peer_away us)).1,(mem_filter.mp hr).2.1⟩)
    refine ⟨by linarith only [a,b],?_⟩
    intro outside
    by_cases h : W ∈ q.neighbors U
    · have no : W ∉ q.neighbors (A.peer U) := fun e => outside (A.separate us wi h e)
      rw [A.absent wi no]
      linarith only [a]
    rw [A.absent wi h]
    linarith only [b,nn']
  exact ⟨by linarith only [a,nn'],fun _ => by linarith only [a]⟩

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.fee_upper
