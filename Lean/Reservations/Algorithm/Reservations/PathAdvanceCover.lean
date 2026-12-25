import Reservations.PathAdvancePrice
import Reservations.PathMiddleSum
import Reservations.PathCoveringBill

/-!
# §6.4. Retaining the actual cost of the lifted forest

All extensions incur at most the full attachment count plus the deficits
of the original edges. The previous upper bound pays separately for the
deficiency of every cyclic block. In an active block, completion loss is
already exact, so its entire deficiency remains available.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Paths.Polygon.Problem
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}

namespace Bands.Region.Schedule
variable {R : d.Region} {q : Schedule R R.children}

def activeDeficit (q : Schedule R R.children) :=
  ∑ J ∈ q.cyclic, if q.active J then q.deficiency J else 0

theorem activeDeficit_nn (q : Schedule R R.children) : 0 ≤ q.activeDeficit :=
  sum_nonneg fun _ _ => ite_nonneg (le_max_right _ _) le_rfl

namespace BlockTrees
variable (B : BlockTrees q)

def cappedLoss := q.attachmentCount + ∑ e ∈ B.all, (1-q.cap e)

def coverAt :=
  2*q.steps.card + q.D/2 + (∑ e ∈ B.fixed, (1-q.cap e)) + B.completionBill - B.cappedLoss

theorem cappedLoss_paid (hx : x ∈ subtourLP n) :
    B.cappedLoss + q.activeDeficit ≤
      2*q.steps.card + q.D/2 + (∑ e ∈ B.fixed, (1-q.cap e)) + B.completionBill := by
  refine (add_le_add (B.bill_left hx) le_rfl).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [residualCost,activeDeficit,← sum_add_distrib]
  refine sum_le_sum fun J hj => ?_
  split
  next h => rw [sub_add_cancel,netCompletion,ite_eq_left h,B.completion_exact]
  rw [add_zero]
  exact B.completion_point hx hj

theorem cappedLoss_exact (active : ∀ J ∈ q.blocks.blocks, q.active J) :
    B.cappedLoss = q.attachmentCount + (∑ e ∈ B.fixed, (1-q.cap e)) + B.completionBill := by
  have he : q.cyclic = q.blocks.blocks :=
    filter_eq_self.mpr fun J hj => (mem_filter.mp (q.cyclic_of_active hj (active J hj))).2
  rw [cappedLoss,all,sum_biUnion B.disjoint,B.fixed_sum,completionBill,he,add_assoc,
    ← sum_add_distrib]
  refine congrArg (q.attachmentCount + ·) (sum_congr rfl fun J hj => ?_)
  change B.loss J = _
  rw [B.loss_split hj,netCompletion,ite_eq_left (active J hj),B.completion_exact]

theorem coverAt_ge (hx : x ∈ subtourLP n) : q.activeDeficit ≤ B.coverAt :=
  le_sub_iff_add_le'.mpr (B.cappedLoss_paid hx)

theorem coverAt_nn (hx : x ∈ subtourLP n) : 0 ≤ B.coverAt :=
  q.activeDeficit_nn.trans (B.coverAt_ge hx)

theorem coverAt_exact (active : ∀ J ∈ q.blocks.blocks, q.active J) :
    B.coverAt = q.D/2 - ∑ s ∈ q.steps, (s.increase R:ℝ) := by
  rw [coverAt,B.cappedLoss_exact active,attachmentCount]
  ring

end BlockTrees
end Bands.Region.Schedule

namespace Grid.PriceFamily
variable {L : d.Schedules hx} {K : Labels n}
  {S : ∀ R, (L.localPlan R).PriceSeed} (P : PriceFamily L S)

def coveredRank :=
  (∑ R, R.price * (P.bases.optimized R).cappedLoss) -
    (2*Nsites L + L.missing/2 + (L.QO + L.QC) + L.HO)

def coverCredit :=
  L.fixedLoss P.bases.optimized + P.bases.optimized.netTotal - (L.QO + L.QC) - L.HO -
    P.coveredRank

theorem rank_under_cap (hc : IsMetric c) (ht : IsKruskal (-c) K)
    (C : ChildTrees d) (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R) :
    requiredRank (P.markedLinks hc ht sub) ≤ P.coveredRank :=
  sub_le_sub (P.bases.optimized.any_path C sub hc ht (P.bases.middleSet K sub)) le_rfl

theorem coverCredit_eq :
    P.coverCredit = ∑ R, R.price * (P.bases.optimized R).coverAt := by
  rw [coverCredit,coveredRank,site_reindex,Schedules.missing,Schedules.fixedLoss,Blocks.netTotal]
  unfold Schedules.specified
  have scale (R : d.Region) : R.price * (2 * ((L.localPlan R).steps.card:ℝ)) =
      2 * (R.price * ((L.localPlan R).steps.card:ℝ)) := mul_left_comm _ _ _
  simp only [BlockTrees.coverAt,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    ← mul_div_assoc,mul_sum,sum_div,scale]
  ring

theorem coverCredit_floor :
    (∑ R, R.price * (L.localPlan R).activeDeficit) ≤ P.coverCredit := by
  rw [P.coverCredit_eq]
  exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
    ((P.bases.optimized R).coverAt_ge hx) (d.positive R.level).le

theorem coverCredit_nn : 0 ≤ P.coverCredit :=
  le_trans (sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le
    (L.localPlan R).activeDeficit_nn) P.coverCredit_floor

end Grid.PriceFamily
end Reservations
#print axioms Reservations.Bands.Region.Schedule.BlockTrees.cappedLoss_exact
#print axioms Reservations.Grid.PriceFamily.coverCredit_floor
#print axioms Reservations.Grid.PriceFamily.rank_under_cap
