import Reservations.PathUnused

/-!
# Rebate for unused grouped-edge slots in Section 6.4

Reprice the heavy basis on the actual grouped edges. The bound uses no
assumption that a skipped string exhausted its two allowed slots.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}
  {S : q.PriceSeed} {B : q.BlockTrees}

theorem OrientedBlock.reprice (b : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (∑ e ∈ H, (1-q.cap e)) ≤ (b.bill G).net + q.blockLosses J +
      q.hardLoss J + q.overcharge J + (Column.f:ℝ)*(b.groupEdges.card:ℝ) := by
  refine le_trans ?_ (add_le_add_left (b.discounted_block G hx hq hj) _)
  have hv : (Column.f:ℝ)*(b.groupEdges.card:ℝ) =
      ∑ e ∈ H, if b.dirs.peer e ∈ b.dirs.grouped b.group (b.dirs.owner e)
        then (Column.f:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [hv,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  rw [cap,q.oriented_mass (b.dirs.actual e he)]
  change face x (b.dirs.owner e) (b.dirs.peer e) ≤ _
  unfold OrientedBlock.effective HeavyDirections.effective
  split_ifs
  · exact sub_le_iff_le_add.mp (le_max_right _ _)
  · exact (add_zero _).symm.le

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem unused_groups (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (Column.f:ℝ)*(2*q.skipSlots (B.heavy J) J - P.groupsAt A J) ≤ A.unused G J := by
  have h := (A.blocks J hj).reprice G hx hq hj
  rw [RegionalDirections.unused,RegionalDirections.blockBill,dite_eq_left hj,
    BlockTrees.prescribedLoss,groupsAt,dite_eq_left hj]
  linarith only [h]

theorem grouped_coefficients : 0.749-2*(Column.f:ℝ) ≤ 0.417 ∧
    (Column.f:ℝ)+0.04 ≤ untestedRate := by
  norm_num [untestedRate,Paths.Global.T,Paths.Price.T,Column.f,Column.rho,Column.v,Column.zeta,Column.mu]

/-- A local comparison for every relevant block. The other block credits and
the local completion mass remain fully visible on the left. -/
theorem net_groups (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    P.blockNet A G J + B.refund J + B.completionCap J + qE*q.hardLoss J +
      q.directBudget J + 0.04*P.groupsAt A J ≤
      0.417*(q.cycles J:ℝ) + 0.365*((q.marked J).card:ℝ) +
        0.256*((q.isolates J).card:ℝ) - 0.744*(q.spare (B.heavy J) J:ℝ) -
        0.372*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  have h := min_le_right (P.openCost A G J) (P.countCost A J)
  have u := P.unused_groups A G hx hq hj.1
  have he := skip_eq_cycles hj (B.basis _ (mem_filter.mp hj.1).1)
  have hg : 0 ≤ P.groupsAt A J := by
    rw [groupsAt,dite_eq_left hj.1]
    exact Nat.cast_nonneg _
  rw [countCost,he] at h
  rw [he] at u
  unfold blockNet countCost
  rw [he]
  linarith only [h,u,mul_le_mul_of_nonneg_right grouped_coefficients.1
    (Nat.cast_nonneg (α:=ℝ) (q.cycles J)),mul_le_mul_of_nonneg_right grouped_coefficients.2 hg]

theorem net_rank (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    P.blockNet A G J ≤
      0.417*(q.cycles J:ℝ) + 0.365*((q.marked J).card:ℝ) +
        0.256*((q.isolates J).card:ℝ) - 0.744*(q.spare (B.heavy J) J:ℝ) -
        0.372*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  have h := P.net_groups A G hx hq hj
  have hg : 0 ≤ P.groupsAt A J := by
    rw [groupsAt,dite_eq_left hj.1]
    exact Nat.cast_nonneg _
  have h₀ : 0 ≤ B.completionCap J := sum_nonneg fun e _ => q.cap_nn hx e
  linarith only [h,hg,h₀,mul_nonneg qe_nonneg (q.hard_nn hx J),q.direct_nonneg hx hq hj.1,
    B.refund_nn (mem_filter.mp hj.1).1]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.net_rank
