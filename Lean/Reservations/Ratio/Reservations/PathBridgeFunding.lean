import Reservations.PathBridgeShare

/-!
# The pressure and articulation allowances together
The proof uses each regional top correction once, and no payment
from the small-excess part of the child allowance.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Region.Schedule Paths.Global
set_option maxHeartbeats 3000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}

namespace Region.Schedule
variable {R : d.Region} (q : Schedule R R.children)

theorem regional_and_bridges (hx : x ∈ subtourLP n) :
    (∑ J ∈ q.cyclic, (q.pressureCredit J + q.bridgeCreditAt J)) + (∑ U ∈ q.final, smallFee (cutSum x U-2)) ≤
    (∑ U ∈ q.final, excessFee (cutSum x U-2)) +
      wi*((∑ U ∈ q.final, q.heavyInc U) + topExtra R) + q.localVa := by
  have hh := sum_le_sum (s:=q.cyclic) fun J _ => q.credit_layers J
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  have he : (∑ J ∈ q.cyclic, q.overcharge J) ≤ ∑ U ∈ q.final, q.heavyInc U := by
    rw [← q.extra_total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ =>
      sum_nonneg fun _ _ => q.extra_nn _
  obtain ⟨h₀,h₁,h₂⟩ := weight_limits
  have h₃ : 0 ≤ wi := h₀.trans h₁
  have h₄ := q.bridge_base hx
  have h₅ := q.positive_layer hx h₂
  have hf : ∀ U, excessFee (cutSum x U-2) =
      (Paths.Price.w₀:ℝ)*(cutSum x U-2) +
      (wi-Paths.Price.w₀)*max (cutSum x U-2-Column.cT) 0 + smallFee (cutSum x U-2) :=
    fun _ => rfl
  simp only [hf,sum_add_distrib,← mul_sum]
  unfold endFee at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he h₃,h₄,
    mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr h₁)]


end Region.Schedule

namespace Schedules
variable (L : Schedules d hx)

theorem pressure_and_bridges (hc : IsMetric c) (r : Fin n) :
    (∑ R, R.price * ∑ J ∈ (L.localPlan R).cyclic,
      ((L.localPlan R).pressureCredit J + (L.localPlan R).bridgeCreditAt J)) +
      L.smallSupport ≤ L.childE + wi*(L.HO + 2*rootCharge hc d r) + L.articulationDraw := by
  have hh : 0 ≤ wi := weight_limits.1.trans weight_limits.2.1
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (top_correction hc d r)) hh)) le_rfl)
  rw [smallSupport,childE,HO,sumFinal,sumFinal,sumFinal,topAllowance,articulationDraw,
    ← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [← mul_add,← mul_add (R.price),mul_left_comm wi,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left ((L.localPlan R).regional_and_bridges hx)
    (d.positive R.level).le

end Schedules
end Reservations.Bands
#print axioms Reservations.Bands.Schedules.pressure_and_bridges
