import Reservations.Interpolation

/-!
# Remaining-child exterior tangents

The rational curve from §14 lies below its supporting affine function.
For the last interval the rate itself varies with the cut excess. The
extra slope term is applied at one, using a decreasing factor.
-/
noncomputable section
namespace Reservations.Envelope
open Column
set_option maxHeartbeats 2600000

def factor (e : ℝ) := (2-e)*(2+(1-(phi:ℝ))*e)/(4+e)
def curve (rate e : ℝ) := 2+e-rate*factor e
def slopeAt (rate m : ℝ) := 1+rate*(1-(phi:ℝ)+12*(2*(phi:ℝ)-1)/(4+m)^2)
def lineAt (rate m fix e : ℝ) := curve rate m+(slopeAt rate m+fix)*(e-m)
def variableRate (e : ℝ) := (rB:ℝ)*(CB/((CH:ℚ):ℝ)*(2-e)+e-1)

theorem tangent_error (rate : ℝ) {m e : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e) :
    lineAt rate m 0 e - curve rate e =
    12*rate*(2*(phi:ℝ)-1)*(e-m)^2/((4+m)^2*(4+e)) := by
  have h₁ : 0 < 4+m := by linarith
  have h₂ : 0 < 4+e := by linarith
  unfold lineAt curve factor slopeAt
  field_simp
  ring

theorem tangent {rate m e : ℝ} (hr : 0 ≤ rate) (hm : 0 ≤ m) (he : 0 ≤ e) :
    curve rate e ≤ lineAt rate m 0 e := by
  apply sub_nonneg.mp
  rw [tangent_error _ hm he]
  have hp : 0 < 2*(phi:ℝ)-1 := by norm_num [phi]
  positivity

theorem decreasing_factor {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    factor b ≤ factor a := by
  have hb := ha.trans hab
  have eq : factor a - factor b = (b-a)*((1-(phi:ℝ)) +
      12*(2*(phi:ℝ)-1)/((4+a)*(4+b))) := by
    have h₁ : 0 < 4+a := by linarith
    have h₂ : 0 < 4+b := by linarith
    unfold factor
    field_simp
    ring
  apply sub_nonneg.mp
  rw [eq]
  have hp : 0 < 2*(phi:ℝ)-1 := by norm_num [phi]
  have ht : 0 < 1-(phi:ℝ) := by norm_num [phi]
  have hz := sub_nonneg.mpr hab
  positivity

def initial : ℝ := (rB:ℝ) * (CB:ℝ)/(CH:ℝ)
def correction : ℝ := (initial-(rB:ℝ))*(3-(phi:ℝ))/5

theorem variable_tangent {e : ℝ} (he : 1 ≤ e) :
    curve (variableRate e) e ≤ lineAt initial 1 correction e := by
  have hr : 0 ≤ initial := by norm_num [initial,rB,CB,CH]
  have hk : 0 ≤ initial - (rB:ℝ) := by norm_num [initial,rB,CB,CH]
  have h := tangent hr (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans he)
  have inc := mul_le_mul_of_nonneg_left (decreasing_factor zero_le_one he)
    (mul_nonneg hk (sub_nonneg.mpr he))
  have rat : variableRate e = initial - (initial-(rB:ℝ))*(e-1) := by
    unfold variableRate initial
    ring
  have f1 : factor 1 = (3-(phi:ℝ))/5 := by unfold factor; ring
  rw [f1] at inc
  rw [rat]
  unfold lineAt curve at h
  unfold lineAt curve correction
  linear_combination h + inc

theorem tangent_value (r m fix c : ℚ) (x : ℝ) :
    value (upperTangent r m fix c) x =
      max ((c:ℝ)*phi*x) ((c:ℝ)*lineAt r m fix x) := by
  unfold upperTangent value
  simp only [value]
  push_cast
  unfold lineAt curve factor slopeAt
  congr 1 <;> ring

end Reservations.Envelope
