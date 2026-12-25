import Reservations.PathAdvanceSavings
import Reservations.CloudDensityCredit

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Region.Schedule Paths.Global
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : Schedules d hx)

theorem offCycle_at_top :
    (∑ R, R.price * ∑ J ∈ (L.localPlan R).cyclic,
      ((L.localPlan R).cutCredit J + (L.localPlan R).offCycleCredit J)) +
      L.smallSupport ≤ L.childE + wi*(L.HO + topAllowance d) + L.articulationDraw := by
  rw [smallSupport,childE,HO,sumFinal,sumFinal,sumFinal,topAllowance,articulationDraw,
    ← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [← mul_add,← mul_add (R.price),mul_left_comm wi,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left ((L.localPlan R).cut_funded hx)
    (d.positive R.level).le

def offCycleTotal := ∑ R, R.price*∑ J ∈ (L.localPlan R).cyclic,
    (L.localPlan R).regionalExtra J

theorem offCycle_total (hc : IsMetric c) (r : Fin n) :
    L.rootReserve hc r + L.offCycleTotal + L.pressureSpent ≤
      Reservations.Grid.PriceFamily.Played.freeLocal hc L r := by
  have h := L.offCycle_at_top
  unfold rootReserve offCycleTotal pressureSpent Reservations.Grid.PriceFamily.Played.freeLocal
  simp only [Region.Schedule.regionalExtra,Region.Schedule.cutExtra,Region.Schedule.offCycleExtra,sum_sub_distrib,sum_add_distrib,mul_sub,mul_add] at h ⊢
  linarith only [h]

end Reservations.Bands.Schedules
#print axioms Reservations.Bands.Schedules.offCycle_total
