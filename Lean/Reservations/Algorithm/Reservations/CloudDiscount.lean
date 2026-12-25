import Reservations.PathAdvanceMixedClose

/-! # Sharper charges for selected chords and additional heavy components

Using six decimals in both terms recovers 0.000987 per discount and
0.000752 per additional nontrivial heavy component. Both inequalities
are consequences of the original rational parameters.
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

namespace PriceRun
open Step Residual Route Paths.Search
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem precise_discount_ledger (M : q.BranchBatch (B.heavy J) (q.portion P.tree J) J) (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) :
    P.localGap A G J + qE*q.hardLoss J + B.completionCap J + ((Column.R:ℝ)-1)*((q.isolates J).card:ℝ) +
      1.160*(q.spare (B.heavy J) J:ℝ) +
      1.320752*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      (1+Paths.Global.T)*M.freeLoss + q.bridgeCreditAt J + q.directBudget J ≤
        (∑ U ∈ M.owners, M.rate U) + q.allMarks J + 0.116013*((P.discounted J).card:ℝ) := by
  have hj := M.path.rel
  have hb := (mem_filter.mp hj.1).1
  have discount : Paths.Global.cs ≤ 0.116013 := by
    norm_num [Paths.Global.cs,Paths.Price.η,Column.rho,Column.v,Column.zeta,Column.mu]
  have close : 1-2*(Column.R:ℝ) ≤ -1.320752 := by
    norm_num [Column.R,Column.B,Column.f,Column.v,Column.zeta,Column.mu,Column.rho]
  have h₀ := min_le_left (P.openCost A G J) (P.countCost A J)
  conv_rhs at h₀ =>
    rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,
      q.rank_decomposition (B.heavy J) hj]
  have positive : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj.1 (B.basis J hb) (q.relevant_two hj))
  have extra : 0 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast q.classes_positive hj.2.1 (B.heavy J))
  have ht := P.branch_premium A G M hx hq
  rw [RegionalDirections.unused,TestBill.net] at ht
  have h₁ : B.prescribedLoss J + M.freeLoss ≤ P.baseBill A G J + q.hardLoss J +
      ∑ U ∈ M.owners, M.due U := by
    rw [baseBill,RegionalDirections.blockBill,dite_eq_left hj.1]
    exact M.ledger (A.blocks J hj.1) G hx hq (hsat J hj.1)
  rw [baseBill] at h₁
  rw [localGap,ite_eq_left hj.2,blockNet,RegionalDirections.unused,TestBill.net]
  rw [allMarks]
  simp only [BranchBatch.rate,← mul_sum,markValue]
  linarith only [h₀,ht,mul_le_mul_of_nonneg_left h₁ tariff_values.2.1,
    B.refund_nn hb,q.pressureCredit_nn J,

    mul_nonneg qe_nonneg (q.hard_nn hx J),
    mul_le_mul_of_nonneg_right missed_rates.2.1 positive,
    mul_le_mul_of_nonneg_right close extra,
    mul_le_mul_of_nonneg_right discount (Nat.cast_nonneg (α:=ℝ) (P.discounted J).card)]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.precise_discount_ledger
