import Reservations.PathAdvanceFlipFee

/-!
# Joint peak payment including the expensive double case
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

theorem combined_peak (wi : W ∈ q.isolates J)
    {z : ℝ} (nn : 0 ≤ z) (top : ∀ V ∈ J ∩ q.ordinary, q.bond q.F V W ≤ z) :
    A.combined W ≤ min 1 z := by
  rw [combined,A.fee_total wi]
  by_cases host : ∃ V ∈ M.traceDoubles, W ∈ q.pendantSet H T J V
  · obtain ⟨V,hv,wv⟩ := host
    have absent : V ∉ A.contributors W := fun h =>
      (mem_sdiff.mp hv).2 (mem_sdiff.mp (mem_filter.mp h).1).1
    have lim := A.foreign_limit wi wv
    rw [erase_eq_of_notMem absent] at lim
    have many : ((A.contributors W).card:ℝ) ≤ 2 := by exact_mod_cast lim
    have rate (U) (hu : U ∈ A.contributors W) : A.fee U W ≤ 0.8*solo z := by
      have diff : V ≠ U := fun eq => absent (eq ▸ hu)
      exact (A.fee_upper wi hu nn top).2 (disjoint_left.mp (q.pendantSet_disjoint diff) wv)
    have bill := sum_le_sum rate
    rw [sum_const,nsmul_eq_mul] at bill
    have single : (∑ U ∈ A.contributors W, A.fee U W) ≤ 1.6*solo z := by
      linarith only [bill,mul_le_mul_of_nonneg_right many (solo_nn nn)]
    have eq := M.paired_demand hv wv
    change M.receipts W + (∑ U ∈ M.traceDoubles, M.doubleFee U W) = _ at eq
    rw [add_left_cancel eq]
    exact (add_le_add single le_rfl).trans
      (double_solos nn (top V (M.sub (M.double_sub hv))) _)
  push Not at host
  rw [sum_eq_zero (f:=fun V => M.doubleFee V W) (fun V hv => ite_eq_right (host V hv)),add_zero]
  have lim : ((A.contributors W).card:ℝ) ≤ 3 := by exact_mod_cast A.contributor_limit wi
  have bill := sum_le_sum (s:=A.contributors W) fun _ hu => (A.fee_upper wi hu nn top).1
  rw [sum_const,nsmul_eq_mul] at bill
  linarith only [bill,mul_le_mul_of_nonneg_right lim (solo_nn nn),solo_nn nn,many_solos nn]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.combined_peak
