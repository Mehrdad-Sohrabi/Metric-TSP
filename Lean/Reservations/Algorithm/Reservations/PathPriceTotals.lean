import Reservations.PathBlockInvoice
import Reservations.PathFullCharges

/-!
# Section 6, summing the local-price inequalities

There is one account per cyclic block. All marks and selected discounts
are counted exactly once. Direct-edge bonuses come from the actual
higher child increments, with no duplicate charge at articulations.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem beyond_total :
    (∑ J ∈ q.cyclic, (A.blockBill G J).beyond) = (A.regionBill G).beyond :=
  sum_subset (show q.cyclic ⊆ q.blocks.blocks from filter_subset _ _)
    (fun J _ hn => by simp [RegionalDirections.blockBill,hn,TestBill.empty])

theorem gross_total (hs : S.Ordinary) :
    (∑ J ∈ q.cyclic, P.gross A G J) = B.completionBill + 2*(Column.f:ℝ)*B.skipCount +
      (1+Paths.Global.T)*(A.regionBill G).beyond + (Column.R:ℝ)*q.markTotal +
      cs*P.selected := by
  rw [P.discount_total hs]
  simp only [gross,sum_add_distrib,← mul_sum,P.beyond_total A G]
  rfl

theorem credits_total (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ J ∈ q.cyclic, credits q J) ≤
      (Column.R:ℝ)*q.terminalRank + qE*q.QC + hiRate * ∑ V ∈ q.final, q.directExtra V := by
  have h : (∑ J ∈ q.cyclic, q.hardLoss J) ≤ q.QC :=
    (sum_le_sum_of_subset_of_nonneg (show q.cyclic ⊆ q.blocks.blocks from filter_subset _ _)
      (fun J _ _ => q.hard_nn hx J)).trans_eq q.hard_total
  simp only [credits,sum_add_distrib,← mul_sum]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h qe_nonneg))
    (q.total_directBudget hx hq)

theorem total (hs : S.Ordinary) (hx : x ∈ subtourLP n) (hq : q.Full) :
    B.completionBill + 2*(Column.f:ℝ)*B.skipCount +
      (1+Paths.Global.T)*(A.regionBill G).beyond + (Column.R:ℝ)*q.markTotal +
      cs*P.selected ≤ (Column.R:ℝ)*q.terminalRank + qE*q.QC +
      hiRate * (∑ V ∈ q.final, q.directExtra V) + ∑ J ∈ q.cyclic, P.openCost A G J := by
  rw [← P.gross_total A G hs]
  simp only [openCost,sum_sub_distrib]
  linarith only [credits_total (q:=q) hx hq]

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily.Played
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} (a : Played P W)

def openTotal := ∑ R, R.price * ∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).openCost (a.dirs R) (a.pairs.earlier R) J

theorem subtotal (hs : ∀ R, (L.quoted chords R).Ordinary)
    (full : ∀ R, (L.localPlan R).Full) :
    P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
      (Column.R:ℝ)*L.markSum + cs*P.selected ≤
    (Column.R:ℝ)*L.termRank + qE*L.QC + L.extra + a.openTotal := by
  have h := sum_le_sum (s:=univ) fun R _ => mul_le_mul_of_nonneg_left
    ((P.search R).total (a.dirs R) (a.pairs.earlier R) (hs R) hx (full R))
      (show 0 ≤ R.price from (d.positive R.level).le)
  simp only [mul_add,sum_add_distrib] at h
  simp only [Blocks.rankCharge,Blocks.netTotal,Blocks.totalSkipped,plan,path,
    Blocks.DirectionPlan.bill,TestBill.total,TestBill.scale,Schedules.markSum,
    PriceFamily.selected,Schedules.termRank,Schedules.QC,Schedules.extra,
    Schedules.sumFinal,openTotal,mul_sum]
  convert h using 1 <;> simp only [mul_sum,mul_left_comm,mul_assoc]

end Grid.PriceFamily.Played
end Reservations
#print axioms Reservations.Grid.PriceFamily.Played.subtotal
