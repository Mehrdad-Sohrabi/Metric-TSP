import Reservations.CloudKruskalActual
import Reservations.CloudCycleLedger

/-! # Removing the premium multiplier from the cycle-rank referrals

The exact decrease in the correction bill offsets the same increase
in covering cost, keeping the original branch assignments unchanged.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}
open Paths.Polygon.Problem (ρ rho_nn)
namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem floor_due (hx : x ∈ subtourLP n) (hq : q.Full) (U : Piece n) :
    (∑ e ∈ M.fiber U, (q.cycleFloor J M.tagged e - (1-q.cap e))) + M.due U ≤
      M.shiftedDue U := by
  rw [due,← sum_add_distrib,shiftedDue]
  split
  next hi =>
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun e he => ?_
    have a := M.assigned he
    have facehi := q.raw_deficit hx hq M.path.rel.1 a.owner a.usable_link
    have cost : 1-q.cap e ≤ (Column.f:ℝ) + q.loss U + surcharge x (M.tip e) := by
      rw [cap,q.oriented_mass a.labelEq,← face]
      linarith only [facehi]
    have nh := q.loss_nn hx (q.ordinary_final (mem_inter.mp a.owner).2)
    rw [cycleFloor]
    split
    · rw [max_def]
      split <;> linarith only [cost,nh,surcharge_nn (x:=x) (M.tip e)]
    linarith only [cost]
  next no =>
    rw [due]
    refine sum_le_sum fun e he => ?_
    have a := M.assigned he
    have out : e ∉ M.tagged ∩ (q.circuit J).pool := by
      intro hit
      exact no (((q.circuit J).assigned_iff
        (M.path.base.sub (mem_sdiff.mp a.edge).1) a.labelEq
        (mem_inter.mp a.owner).2 a.usable_link).mpr (mem_inter.mp hit).2)
    rw [cycleFloor,ite_eq_right out,sub_self,zero_add]

theorem floor_ledger (D : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.dirs.Saturated) :
    (∑ e ∈ H, q.cycleFloor J M.tagged e) + M.outsideLoss ≤
      (D.bill G).shared + q.blockLosses J + q.overcharge J - (D.bill G).dPlus +
      q.hardLoss J + ∑ U ∈ M.owners, M.shiftedDue U := by
  have h := sum_le_sum (s:=M.owners) (fun U _ => M.floor_due hx hq U)
  have ext : (∑ e ∈ H \ q.trialEdges T J, (q.cycleFloor J M.tagged e - (1-q.cap e))) =
      ∑ e ∈ H, (q.cycleFloor J M.tagged e - (1-q.cap e)) := by
    refine sum_subset sdiff_subset fun e he no => ?_
    rw [cycleFloor,ite_eq_right (show e ∉ M.tagged ∩ (q.circuit J).pool from
      fun hit => no (M.tagged_sub (mem_inter.mp hit).1)),sub_self]
  rw [sum_add_distrib,M.sum_fibers,ext,sum_sub_distrib] at h
  have free : M.outsideLoss ≤ M.freeLoss :=
    sum_le_sum_of_subset_of_nonneg (show M.outsideFree ⊆ M.free from sdiff_subset)
      (fun _ hu _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp hu).1).2))
  linarith only [h,free,M.ledger D G hx hq hs]

end BranchBatch
namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

theorem cycle_premium (hx : x ∈ subtourLP n) (hq : q.Full) (hsat : A.Saturated) :
    Paths.Global.T*(A.unused G J - 2*(Column.f:ℝ)*q.skipSlots (B.heavy J) J +
      B.prescribedLoss J + N.outsideLoss - P.baseBill A G J - q.hardLoss J -
      (∑ U ∈ N.owners, N.shiftedDue U) +
      (Column.f:ℝ)*((∑ U ∈ N.owners, ((N.exceptional U).card:ℝ)) -
        (2*(q.spare (B.heavy J) J:ℝ)+4*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1)))) ≤
      P.xp A G J := by
  have hj := N.path.rel
  have pay := N.funded_floor (A.blocks J hj.1) G P.labels hx hq
    (P.order J (mem_filter.mp hj.1).1)
  have bill := N.floor_ledger (A.blocks J hj.1) G hx hq (hsat J hj.1)
  rw [xp,show Paths.Global.T = ρ/(Column.v:ℝ) by simp [Paths.Global.T,Paths.Price.T,ρ],
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ v_pos.le
  rw [RegionalDirections.premiumGap,RegionalDirections.priorAt,dite_eq_left hj.1,
    RegionalDirections.unused,baseBill,RegionalDirections.blockBill,dite_eq_left hj.1]
  unfold baseCount at pay
  linarith only [pay,mul_le_mul_of_nonneg_left bill rho_nn]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.cycle_premium
