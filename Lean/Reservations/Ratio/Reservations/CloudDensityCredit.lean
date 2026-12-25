import Reservations.CloudDensityRegion
import Reservations.CloudCycleCredit

/-! # The strengthened regional budget

Only the first price interval changes. A subpool need not include
any particular terminal, so the original terminal supplement remains
valid on the second interval. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3100000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {U : Piece n}



def cutExtra (J) := q.cutCredit J - q.pressureCredit J

theorem cutExtra_nn (J) : 0 ≤ q.cutExtra J := sub_nonneg.mpr (q.pressure_le_credit J)

def regionalExtra (J) := q.offCycleExtra J + q.cutExtra J

theorem regionalExtra_nn (hx : x ∈ subtourLP n) (J) : 0 ≤ q.regionalExtra J :=
  add_nonneg (q.offCycleExtra_nn hx J) (q.cutExtra_nn J)

theorem cut_base (hx : x ∈ subtourLP n) :
    (∑ J ∈ q.cyclic, q.offCycleCredit J) +
      (Paths.Price.w₀:ℝ)*(∑ J ∈ q.cyclic, max (q.peakCut J) 0) ≤
      q.localVa + (Paths.Price.w₀:ℝ)*((∑ U ∈ q.final, (cutSum x U - 2)) + topExtra R) := by
  have hb := sum_le_sum (s:=q.final) fun U hu => q.offCycle_unit hx hu
  rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (q.patch_vertices _ Subset.rfl),sum_add_distrib,← mul_sum] at hb

  rw [q.offCycleAt_sum,localVa]
  linarith only [hb,mul_le_mul_of_nonneg_left (q.positive_selected hx) weight_limits.1]

theorem cut_funded (hx : x ∈ subtourLP n) :
    (∑ J ∈ q.cyclic, (q.cutCredit J + q.offCycleCredit J)) + (∑ U ∈ q.final, smallFee (cutSum x U-2)) ≤
    (∑ U ∈ q.final, excessFee (cutSum x U-2)) +
      wi*((∑ U ∈ q.final, q.heavyInc U) + topExtra R) + q.localVa := by
  have hh := sum_le_sum (s:=q.cyclic) fun J _ => q.cut_credit_layers J
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  have he : (∑ J ∈ q.cyclic, q.overcharge J) ≤ ∑ U ∈ q.final, q.heavyInc U := by
    rw [← q.extra_total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ =>
      sum_nonneg fun _ _ => q.extra_nn _
  obtain ⟨h₀,h₁,h₂⟩ := weight_limits
  have h₃ : 0 ≤ wi := h₀.trans h₁
  have h₄ := q.cut_base hx
  have h₅ := q.positive_layer hx h₂
  have hf : ∀ U, excessFee (cutSum x U-2) =
      (Paths.Price.w₀:ℝ)*(cutSum x U-2) +
      (wi-Paths.Price.w₀)*max (cutSum x U-2-Column.cT) 0 + smallFee (cutSum x U-2) :=
    fun _ => rfl
  simp only [hf,sum_add_distrib,← mul_sum]
  unfold endFee at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he h₃,h₄,
    mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr h₁)]



end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.cut_funded
