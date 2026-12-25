import Reservations.PathActualSearch

/-!
# Sections 6.4 and 6.7, exact saving in the covering tree

The available credit is the difference between the stated allowance
and the realized loss of the optimized basis. It includes unused
incidences even when the basis itself has not changed.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {T : Labels q.final.card}
  {S : q.PriceSeed} {B : q.BlockTrees}

namespace RegionalDirections
variable (A : RegionalDirections B T) (G : Edges n)

def unused (J) := (A.blockBill G J).net + q.blockLosses J + q.hardLoss J + q.overcharge J +
  2*(Column.f:ℝ)*q.skipSlots (B.heavy J) J - B.prescribedLoss J

theorem unused_nn (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    0 ≤ A.unused G J := by
  have h := A.each_block G hx hq (mem_filter.mp hj).1
  rw [ite_eq_left hj] at h
  exact sub_nonneg.mpr h

end RegionalDirections

def BlockTrees.refund (B : BlockTrees q) (J) :=
  B.prescribedLoss J - B.optimize.choose.prescribedLoss J

theorem BlockTrees.refund_nn (B : BlockTrees q) (hj : J ∈ q.blocks.blocks) :
    0 ≤ B.refund J := sub_nonneg.mpr (B.optimize.choose_spec.improves hj)

def PriceRun.blockNet (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n) (J) :=
  min (P.openCost A G J) (P.countCost A J) - A.unused G J - B.refund J

theorem PriceRun.blockNet_bound (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
    {J : Finset (Piece n)} :
    P.blockNet A G J ≤ B.optimize.choose.prescribedLoss J + B.netCompletion J -
      (A.blockBill G J).shared + (A.blockBill G J).dPlus +
      Paths.Global.T*(A.blockBill G J).beyond +
      (Column.R:ℝ)*(∑ U ∈ q.marked J, q.mark U (usable R.graph J U)) +
      cs*((P.discounted J).card:ℝ) - q.blockLosses J -
      (1+qE)*q.hardLoss J - q.overcharge J -
      (Column.R:ℝ)*BlockTrees.rankCost q J - q.directBudget J := by
  unfold blockNet RegionalDirections.unused BlockTrees.refund
  have h := min_le_left (P.openCost A G J) (P.countCost A J)
  simp only [PriceRun.openCost,PriceRun.gross,PriceRun.credits,TestBill.net] at h ⊢
  linarith only [h]

end Reservations.Bands.Region.Schedule
