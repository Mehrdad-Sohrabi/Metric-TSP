import Reservations.PathAdvancePairLayer
import Reservations.PathAdvanceEndForest

/-! # A uniform charge for two heavy components without spare terminals -/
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
variable {B : q.BlockTrees} {N : q.BranchBatch (B.heavy J) T J} (C : N.TracePlan)

theorem pair_forest (hx : x ∈ subtourLP n) (hq : q.Full)
    (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (ha : q.spare (B.heavy J) J = 0) (hk : (q.heavyClasses (B.heavy J) J).card = 2)
    (add : Piece n → ℝ)
    (safe : ∀ W ∈ q.isolates J \ q.marked J, ∀ z : ℝ, 0 ≤ z →
      (∀ V ∈ J ∩ q.ordinary, q.bond q.F V W ≤ z) → C.combined W + add W ≤ mixedDebt z) :
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J +
      0.07*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) +
      (∑ W ∈ q.isolates J \ q.marked J, add W) ≤
    B.completionCap J + q.directBudget J + 0.2295 + 0.038*q.endHeight J := by
  have hj := N.path.rel
  obtain ⟨S,g,p,_,top,eq⟩ := maximal_assignments hj
  have paid := Orientation.affine_integral hx hq hj N.path.base (B.best _ (mem_filter.mp hj.1).1)
    g 1.212 (-0.426) 0.786 (fun o => o.pair_layer g hj N.path.base many ha hk)
  rw [←eq] at paid
  have stars : (∑ W ∈ q.isolates J \ q.marked J, (C.combined W + add W)) ≤
      ∑ W ∈ q.isolates J \ q.marked J, mixedDebt (q.bond q.F (p W) W) :=
    sum_le_sum fun W hw => safe W hw _ (q.bond_nn hx ..) (top W)
  rw [sum_add_distrib] at stars
  have splitMarks := sum_inter_add_sum_sdiff (q.marked J) (q.isolates J) (q.height J)
  rw [inter_comm] at splitMarks
  rw [←sum_inter_add_sum_sdiff (q.isolates J) (q.marked J)]
  unfold BlockTrees.completionCap endHeight
  have small : (Column.ell:ℝ)*0.786 ≤ 0.2295 := by norm_num [Column.ell]
  linarith only [stars,C.mixed_height hx hq,paid,splitMarks,small]

theorem pair_base (hx : x ∈ subtourLP n) (hq : q.Full)
    (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (ha : q.spare (B.heavy J) J = 0) (hk : (q.heavyClasses (B.heavy J) J).card = 2) :
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J +
      0.07*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) ≤
    B.completionCap J + q.directBudget J + 0.2295 + 0.038*q.endHeight J := by
  have h := C.pair_forest hx hq many ha hk (fun _ => 0) fun W hw _ nn top => by
    rw [add_zero]
    exact le_min (C.combined_cap (mem_sdiff.mp hw).1 nn top)
      (C.combined_peak (mem_sdiff.mp hw).1 nn top)
  simpa only [sum_const_zero,add_zero] using h

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.pair_base
