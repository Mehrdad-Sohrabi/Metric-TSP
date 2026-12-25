import Reservations.PathPressureLayers

/-!
# The two rate intervals in the cycle calculation
A block may choose any rate from zero to the largest weight. The maximum
net of terminal supplements occurs at one of the three breakpoints.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
open Paths.Global
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)}

theorem weight_limits : 0 ≤ (Paths.Price.w₀:ℝ) ∧ (Paths.Price.w₀:ℝ) ≤ wi ∧
    0 ≤ (Column.cT:ℝ) := by
  exact ⟨by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Paths.Price.w₀),
    by exact_mod_cast (by decide +kernel : Paths.Price.w₀ ≤ Paths.Price.wi),
    by norm_num [Column.cT]⟩

def endFee (J : Finset (Piece n)) := (Column.cT:ℝ)*((q.activeEnds J).card:ℝ)

def pressureCredit (J : Finset (Piece n)) :=
  max 0 (max ((Paths.Price.w₀:ℝ)*q.exposedPressure J)
    (wi*q.exposedPressure J - (wi-Paths.Price.w₀)*q.endFee J))

theorem pressureCredit_nn (J) : 0 ≤ q.pressureCredit J := le_max_left _ _

theorem base_credit (J) :
    (Paths.Price.w₀:ℝ)*q.exposedPressure J ≤ q.pressureCredit J :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem weight_le_credit (J) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ wi) :
    w*q.exposedPressure J - max (w-Paths.Price.w₀) 0*q.endFee J ≤ q.pressureCredit J := by
  rcases le_total w (Paths.Price.w₀:ℝ) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul,sub_zero]
    rcases le_total 0 (q.exposedPressure J) with hp|hp
    · exact (mul_le_mul_of_nonneg_right h hp).trans (q.base_credit J)
    exact (mul_nonpos_of_nonneg_of_nonpos h₀ hp).trans (q.pressureCredit_nn J)
  rw [max_eq_left (sub_nonneg.mpr h)]
  rcases le_total (q.exposedPressure J) (q.endFee J) with hp|hp
  · refine le_trans ?_ (q.base_credit J)
    linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h)]
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h₁)]

theorem terminal_credit (J) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ wi) :
    w*q.exposedPressure J -
      max (w-Paths.Price.w₀) 0*(Column.cT:ℝ)*((q.terminals J).card:ℝ) ≤ q.pressureCredit J := by
  rw [mul_assoc]
  refine le_trans (sub_le_sub le_rfl ?_) (q.weight_le_credit J h₀ h₁)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (q.activeEnds_sub J))) weight_limits.2.2) (le_max_right _ _)

theorem standard_credit (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (Paths.Price.w₀:ℝ)*((q.circuit J).pressure - 3*q.hardLoss J) ≤ q.pressureCredit J :=
  (mul_le_mul_of_nonneg_left (q.exposure hx hq hj) weight_limits.1).trans (q.base_credit J)

theorem credit_layers (J) :
    q.pressureCredit J ≤
      (Paths.Price.w₀:ℝ)*max (q.netPressure J) 0 +
      (wi-Paths.Price.w₀)*max (q.netPressure J - q.endFee J) 0 +
      wi*q.overcharge J := by
  obtain ⟨h₀,h₁,_⟩ := weight_limits
  have h₂ := sub_nonneg.mpr h₁
  have ho : 0 ≤ q.overcharge J := sum_nonneg fun _ _ => q.extra_nn _
  have hu : 0 ≤ wi := h₀.trans h₁
  have h₃ := le_max_left (q.netPressure J) 0
  have h₄ := le_max_left (q.netPressure J - q.endFee J) 0
  have h₅ := le_max_right (q.netPressure J - q.endFee J) 0
  refine max_le ?_ (max_le ?_ ?_)
  · exact add_nonneg (add_nonneg (mul_nonneg h₀ (le_max_right _ _)) (mul_nonneg h₂ h₅))
      (mul_nonneg hu ho)
  · unfold netPressure at *
    linarith only [mul_le_mul_of_nonneg_left h₃ h₀,mul_nonneg h₂ h₅,
      mul_le_mul_of_nonneg_right h₁ ho]
  unfold netPressure at *
  linarith only [mul_le_mul_of_nonneg_left h₃ h₀,mul_le_mul_of_nonneg_left h₄ h₂]

def smallFee (e : ℝ) := if e ≤ (Column.y:ℝ) then 1.25*max (e-0.20) 0 else 0

theorem smallFee_nn (e) : 0 ≤ smallFee e :=
  ite_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) le_rfl

theorem regional_credit (hx : x ∈ subtourLP n) :
    (∑ J ∈ q.cyclic, q.pressureCredit J) + (∑ U ∈ q.final, smallFee (cutSum x U-2)) ≤
    (∑ U ∈ q.final, excessFee (cutSum x U-2)) +
      wi*((∑ U ∈ q.final, q.heavyInc U) + topExtra R) := by
  have hh := sum_le_sum (s:=q.cyclic) fun J _ => q.credit_layers J
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  have he : (∑ J ∈ q.cyclic, q.overcharge J) ≤ ∑ U ∈ q.final, q.heavyInc U := by
    rw [← q.extra_total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ =>
      sum_nonneg fun _ _ => q.extra_nn _
  obtain ⟨h₀,h₁,h₂⟩ := weight_limits
  have h₃ : 0 ≤ wi := h₀.trans h₁
  have h₄ := q.positive_zero hx
  have h₅ := q.positive_layer hx h₂
  have hf : ∀ U, excessFee (cutSum x U-2) =
      (Paths.Price.w₀:ℝ)*(cutSum x U-2) +
      (wi-Paths.Price.w₀)*max (cutSum x U-2-Column.cT) 0 + smallFee (cutSum x U-2) :=
    fun _ => rfl
  simp only [hf,sum_add_distrib,← mul_sum]
  unfold endFee at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he h₃,mul_le_mul_of_nonneg_left h₄ h₀,
    mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr h₁)]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.regional_credit
