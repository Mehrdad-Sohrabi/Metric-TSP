import Reservations.JointTent
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Price of the spoke forest after paying for omitted attachments

The two endpoint bounds on the logarithmic mean are the enclosures
of the manuscript. Only the unfinished part of a large increment
is converted at rate η, and the factor 1+u is dropped after checking
positivity.
-/
noncomputable section
namespace Reservations.Assembly.Discount
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 3400000
set_option maxRecDepth 6200

theorem mean_range : 0.05804 ≤ Spokes.meanHeight ∧ Spokes.meanHeight ≤ (Sites.hbarMax:ℝ) := by
  have hm := Analysis.spoke_mean
  have a : (0.05804:ℝ) ≤ Sites.hbarMin := by
    have x := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : (0.05804:ℚ) ≤ Sites.hbarMin)
    norm_num at x ⊢
    exact x
  rw [Spokes.meanHeight,Spokes.length,← Real.log_div (by norm_num) (by norm_num)]
  have h₁ : (Sites.hMin:ℝ) = 0.046 := by norm_num [Sites.hMin]
  have h₂ : (Sites.hMax:ℝ) = 0.07204 := by norm_num [Sites.hMax]
  rw [h₁,h₂] at hm
  exact ⟨a.trans hm.1,hm.2⟩

def η := (1+(Column.u:ℝ))*2.70*Spokes.meanHeight/0.734/(cQ:ℝ)
def face (z I : ℝ) :=
  2.70*(1+(Column.u:ℝ))*(Spokes.meanHeight/0.734*(I-1.101) - (z+Bands.ratio))

theorem upper_height : Spokes.meanHeight ≤ 0.059 := by
  apply mean_range.2.trans
  have x := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Sites.hbarMax ≤ (0.059:ℚ))
  norm_num at x ⊢
  exact x

theorem eta_range : 0 ≤ η ∧ η ≤ 1 := by
  unfold η
  norm_num [Column.u,Column.cQ]
  constructor <;> linarith only [mean_range.1,upper_height]

theorem basic_price {z Δ X I Y : ℝ} (hz : 0.61 ≤ z) (pos : 0 < Δ)
    (line : Δ ≤ (Sites.lam:ℝ)*(X-1.101) - 2.70*(z+0.07220))
    (free : 0 ≤ Y) (hy : (cQ:ℝ)*(X-I) ≤ Y) :
    Δ ≤ face z I + Y := by
  have hr : Bands.ratio ≤ 0.07220 := by norm_num [Bands.ratio,Column.ds,Column.rho,Column.u]
  have he : (Sites.lam:ℝ) = 2.70*0.05804/0.734 := by norm_num [Sites.lam,Sites.lambdaS]
  rw [he] at line
  have hx : 0 ≤ X-1.101 := by linarith only [hz,pos,line]
  have hc := mul_le_mul_of_nonneg_right mean_range.1 hx
  have improved : Δ ≤ face z X := by
    have up : 0 ≤ (Column.u:ℝ)*Δ := mul_nonneg (by norm_num [Column.u]) pos.le
    have h : Δ ≤ 2.70*(Spokes.meanHeight/0.734*(X-1.101)-(z+Bands.ratio)) := by
      norm_num at line hr hc ⊢
      linarith only [line,hr,hc]
    unfold face
    linarith only [up,mul_le_mul_of_nonneg_left h
      (show 0 ≤ 1+(Column.u:ℝ) by norm_num [Column.u])]
  have hy' : η*((cQ:ℝ)*(X-I)) ≤ Y :=
    (mul_le_mul_of_nonneg_left hy eta_range.1).trans (mul_le_of_le_one_left free eta_range.2)
  have eq : η*((cQ:ℝ)*(X-I)) = face z X - face z I := by
    unfold η face
    rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num [Column.cQ] : (cQ:ℝ) ≠ 0)]
    ring
  linarith only [improved,hy',eq]

#print axioms basic_price
end Reservations.Assembly.Discount
