import Reservations.Events

/-!
# Exact interpolation and scaling of conditional charges

These constructions saturate the relevant mean without violating
pointwise upper bounds. They also cover a zero source and the case
where the initial charge already fills all available room.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 900000

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

theorem stage_mono (j : J) (b C pos : Bool) {g h : Draw J A}
    (le : ∀ x s, g x s ≤ h x s) :
    D.stageMean j b C pos g ≤ D.stageMean j b C pos h :=
  mul_le_mul_of_nonneg_left (D.mean_mono (fun x s =>
    mul_le_mul_of_nonneg_left (le x s) (ind_nonneg _))) (by norm_num)

theorem stage_congr (j : J) (b C pos : Bool) {g h : Draw J A}
    (same : ∀ (x : Mask A) s, x (D.mark j) = 0 →
      decide (x (D.value j b) = 0) = C → decide (s j = b) = pos → g x s = h x s) :
    D.stageMean j b C pos g = D.stageMean j b C pos h := by
  unfold stageMean
  apply congrArg ((8:ℝ) * ·)
  apply congrArg D.mean
  funext x s
  unfold stage ind
  split
  next he => rw [same x s he.1 he.2.1 he.2.2]
  · ring

def extendFee (j : J) (b C : Bool) (g cap : Draw J A) (t : ℝ) (x : Mask A) (s : J → Bool) :=
  let μ := D.stageMean j b C false g
  let h := D.stageMean j b C false cap
  g x s + ((t-μ)/(h-μ)) * (cap x s - g x s)

theorem extend_bounds {j : J} {b C : Bool} {g cap : Draw J A} {t : ℝ}
    (point : ∀ x s, g x s ≤ cap x s)
    (lo : D.stageMean j b C false g ≤ t)
    (hi : t ≤ D.stageMean j b C false cap)
    (x : Mask A) (s : J → Bool) :
    g x s ≤ D.extendFee j b C g cap t x s ∧ D.extendFee j b C g cap t x s ≤ cap x s := by
  have hp := sub_nonneg.mpr (point x s)
  have hn := sub_nonneg.mpr lo
  have hc := sub_nonneg.mpr (lo.trans hi)
  have ha := div_nonneg hn hc
  have hb : (t-D.stageMean j b C false g)/(D.stageMean j b C false cap-D.stageMean j b C false g) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) hc
  unfold extendFee
  exact ⟨le_add_of_nonneg_right (mul_nonneg ha hp),
    by dsimp only; linarith only [mul_le_of_le_one_left hp hb]⟩

theorem extend_mean {j : J} {b C : Bool} {g cap : Draw J A} {t : ℝ}
    (lo : D.stageMean j b C false g ≤ t)
    (hi : t ≤ D.stageMean j b C false cap) :
    D.stageMean j b C false (D.extendFee j b C g cap t) = t := by
  unfold extendFee
  rw [D.stage_add,D.stage_mul,D.stage_sub]
  by_cases he : D.stageMean j b C false cap-D.stageMean j b C false g = 0
  · rw [he,mul_zero]
    linarith only [lo,hi,he]
  · rw [div_mul_cancel₀ _ he]
    ring

def takeFee (j : J) (b C pos : Bool) (v : Draw J A) (t : ℝ) (x : Mask A) (s : J → Bool) :=
  (t/D.stageMean j b C pos v) * v x s

theorem take_bounds {j : J} {b C pos : Bool} {v : Draw J A} {t : ℝ}
    (point : ∀ x s, 0 ≤ v x s) (lo : 0 ≤ t) (hi : t ≤ D.stageMean j b C pos v)
    (x : Mask A) (s : J → Bool) :
    0 ≤ D.takeFee j b C pos v t x s ∧ D.takeFee j b C pos v t x s ≤ v x s :=
  ⟨mul_nonneg (div_nonneg lo (lo.trans hi)) (point x s),
    mul_le_of_le_one_left (point x s) (div_le_one_of_le₀ hi (lo.trans hi))⟩

theorem take_mean {j : J} {b C pos : Bool} {v : Draw J A} {t : ℝ}
    (lo : 0 ≤ t) (hi : t ≤ D.stageMean j b C pos v) :
    D.stageMean j b C pos (D.takeFee j b C pos v t) = t := by
  unfold takeFee
  rw [D.stage_mul]
  by_cases he : D.stageMean j b C pos v = 0
  · rw [he,mul_zero]
    linarith only [he,lo,hi]
  · rw [div_mul_cancel₀ _ he]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.extend_mean
#print axioms Reservations.Selection.System.take_mean
