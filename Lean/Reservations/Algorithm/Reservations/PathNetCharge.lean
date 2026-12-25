import Reservations.PathUnused

/-!
# The net charge of the active complex blocks, Sections 6.4–6.8

Combining the unused covering-tree allowance with its optimized
exchange refund gives the exact spare room in the tree comparison.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem surplus (hx : x ∈ subtourLP n) (hq : q.Full)
    {s : Finset (Finset (Piece n))} (hs : s ⊆ q.cyclic) :
    (∑ J ∈ s, min (P.openCost A G J) (P.countCost A J)) ≤
      (∑ J ∈ s, P.blockNet A G J) +
      (A.regionBill G).net + q.QO + q.QC + (∑ U ∈ q.final, q.heavyInc U) +
      2*(Column.f:ℝ)*B.skipCount - ∑ e ∈ B.optimize.choose.fixed, (1-q.cap e) := by
  let extra := fun J => (A.blockBill G J).net + q.blockLosses J + q.hardLoss J +
    q.overcharge J + 2*(Column.f:ℝ)*(if J ∈ q.cyclic then q.skipSlots (B.heavy J) J else 0) -
    B.optimize.choose.prescribedLoss J
  have bound : ∑ J ∈ s, (A.unused G J + B.refund J) ≤ ∑ J ∈ q.blocks.blocks, extra J := by
    refine le_trans (b := ∑ J ∈ s, extra J) (le_of_eq (sum_congr rfl fun J hj => ?_))
      (sum_le_sum_of_subset_of_nonneg (hs.trans (filter_subset _ _)) fun J hj _ =>
        sub_nonneg.mpr ((B.optimize.choose_spec.improves hj).trans (A.each_block G hx hq hj)))
    simp only [extra,ite_eq_left (hs hj),RegionalDirections.unused,BlockTrees.refund]
    ring
  have he : (∑ J ∈ q.blocks.blocks, if J ∈ q.cyclic then q.skipSlots (B.heavy J) J else 0) =
      B.skipCount := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show q.cyclic ⊆ q.blocks.blocks from
      filter_subset _ _)]
    rfl
  simp only [extra,sum_sub_distrib,sum_add_distrib,← mul_sum,q.loss_total,q.hard_total,
    q.extra_total,he] at bound
  rw [RegionalDirections.regionBill,TestBill.net_total,B.optimize.choose.fixed_sum]
  simp only [blockNet,sum_sub_distrib]
  linarith only [bound]

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily.Played
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {K T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

def afterLocal := ∑ R, R.price * ∑ J ∈ (L.localPlan R).cyclic.filter
    (fun J => (L.localPlan R).active J ∧ (L.localPlan R).complex J),
  (P.search R).blockNet (a.dirs R) (a.pairs.earlier R) J

def treeSurplus := a.plan.bill.shared + (L.QO + L.QC) + a.plan.bill.beyond + L.HO -
  a.plan.bill.dPlus + 2*(Column.f:ℝ)*P.bases.totalSkipped - L.fixedLoss P.bases.optimized

theorem treeSurplus_ge (full : ∀ R, (L.localPlan R).Full) :
    P.bases.exchangeGain ≤ a.treeSurplus := by
  exact sub_le_sub (a.plan.charged full) le_rfl

theorem complex_net (full : ∀ R, (L.localPlan R).Full) :
    a.complexNeed ≤ a.afterLocal + a.treeSurplus := by
  have h := sum_le_sum (s := univ) fun R _ => mul_le_mul_of_nonneg_left
    ((P.search R).surplus (a.dirs R) (a.pairs.earlier R) hx (full R)
      (filter_subset (fun J => (L.localPlan R).active J ∧ (L.localPlan R).complex J)
        (L.localPlan R).cyclic)) (show 0 ≤ R.price from (d.positive R.level).le)
  have hn : a.plan.bill.net = ∑ R, R.price*((a.dirs R).regionBill (a.pairs.earlier R)).net := by
    simp only [Blocks.DirectionPlan.bill,TestBill.net_total,TestBill.net_scale]
    rfl
  have hs : (∑ R, R.price * (2*(Column.f:ℝ)*(P.bases R).skipCount)) =
      2*(Column.f:ℝ)*P.bases.totalSkipped := by
    rw [Blocks.totalSkipped,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at h
  rw [hs,← hn,TestBill.net] at h
  unfold complexNeed afterLocal treeSurplus Schedules.fixedLoss Schedules.specified Schedules.QO
    Schedules.QC Schedules.HO Schedules.sumFinal Blocks.optimized
  simp only [mul_sub,sum_sub_distrib]
  linarith only [h]

theorem net_tree (C : ChildTrees d) (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R)
    (hc : IsMetric c) (ht : IsKruskal (-c) K) (M : Finset (Fin (C.fullPrescription K).count)) :
    (((C.fullPrescription K).withMid M).links L hc ht).path ≤
      2*Nsites L + L.missing/2 + a.plan.bill.shared + (L.QO + L.QC) + a.plan.bill.beyond +
        L.HO - a.plan.bill.dPlus + P.bases.rankCharge - a.treeSurplus := by
  unfold treeSurplus Blocks.rankCharge
  linarith only [P.bases.optimized.covering_bound C sub hc ht M,
    P.bases.net_invariant P.bases.optimized]

end Grid.PriceFamily.Played
end Reservations
#print axioms Reservations.Grid.PriceFamily.Played.complex_net
