import Reservations.PathPressureCredit
import Reservations.PathRootPrice

/-!
# Integration of the local cycle comparison over the whole hierarchy
Each region uses a simultaneous bound and there is only one correction
for the top cut. The last part of the child fee is still available.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Region.Schedule Paths.Global
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : Schedules d hx)

def smallSupport := L.sumFinal (fun _ U => smallFee (cutSum x U-2))

theorem smallSupport_nn : 0 ≤ L.smallSupport :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le (sum_nonneg fun _ _ => smallFee_nn _)

theorem pressure_funded (hc : IsMetric c) (r : Fin n) :
    (∑ R, R.price * ∑ J ∈ (L.localPlan R).cyclic, (L.localPlan R).pressureCredit J) +
      L.smallSupport ≤ L.childE + wi*(L.HO + 2*rootCharge hc d r) := by
  have hh : 0 ≤ wi := weight_limits.1.trans weight_limits.2.1
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (top_correction hc d r)) hh))
  rw [smallSupport,childE,HO,sumFinal,sumFinal,sumFinal,topAllowance,
    ← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [← mul_add,← mul_add (R.price),mul_left_comm wi,← mul_add]
  exact mul_le_mul_of_nonneg_left ((L.localPlan R).regional_credit hx) (d.positive R.level).le

end Reservations.Bands.Schedules
#print axioms Reservations.Bands.Schedules.pressure_funded
