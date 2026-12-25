import Reservations.NonmixedActual

/-!
# Selective mixed charges

Only masses on the two stated target intervals pay the additional
incoming rate. For the other children the unscaled mixed multiplier
is already sufficient.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000

def surcharge (z : ℝ) := (1-factor .mixed z)*min z 0.37

theorem surcharge_cases (z : ℝ) :
    surcharge z =
      if 0.335 < z ∧ z < 0.50 then 0.0339*min z 0.37
      else if 0.50 ≤ z ∧ z ≤ 0.53 then 0.015*min z 0.37 else 0 := by
  unfold surcharge factor
  simp only [ite_true]
  split_ifs <;> first | ring1 | (exfalso; first | linarith | grind)

theorem surcharge_bounds {z : ℝ} (hz : 0 ≤ z) : 0 ≤ surcharge z ∧ surcharge z ≤ 0.0339*z := by
  obtain ⟨h0,h1⟩ := factor_bounds z
  have h : 0 ≤ min z (0.37:ℝ) := le_min hz (by norm_num)
  refine ⟨mul_nonneg (by linarith) h,?_⟩
  unfold surcharge
  exact mul_le_mul (by linarith) (min_le_left _ _) h (by norm_num)

theorem mixed_max (z : ℝ) : ω .mixed z ≤ min z 0.37 := by
  have h0 := Stage.price_le .combined z
  change ω .mixed z ≤ z at h0
  refine le_min h0 ?_
  rcases le_total z 0.37 with h|h
  · exact h0.trans h
  have h1 : τ z ≤ (1-z)*bStar := min_le_right _ _
  have h2 : min z (1-z) ≤ z := min_le_left _ _
  simp only [ω,ite_true]
  norm_num [bStar] at h1
  norm_num [splitWeight]
  linarith only [h,h1,h2]

theorem mixed_point {z X : ℝ} (hx : 0 ≤ X) :
    reduced true z (ω .mixed z-surcharge z) X ≤ demand .mixed false z X := by
  have hp : price .mixed z X ≤ ω .mixed z := by
    have h1 : 0 ≤ (φ-1/2)*X := mul_nonneg (by norm_num [φ]) hx
    have h2 := mul_nonneg (j_nonneg z) (le_max_left 0 (X-pivot))
    have h3 : 0 ≤ chargeL .mixed z * max 0 (2*X-0.33) :=
      mul_nonneg (by unfold chargeL; split_ifs <;> norm_num) (le_max_left _ _)
    simp only [price,Ω]
    linarith only [h1,h2,h3]
  have hc : 0 ≤ capPrice .mixed z := by unfold capPrice; split_ifs <;> norm_num
  have h0 := mul_le_mul_of_nonneg_left (hp.trans (mixed_max z))
    (sub_nonneg.mpr (factor_bounds z).2)
  have h : reduced true z (ω .mixed z-surcharge z) X =
      reduced true z (ω .mixed z) X - surcharge z := by unfold reduced; ring
  rw [h,reduced_true]
  simp only [demand,Bool.false_eq_true,ite_false,surcharge]
  linarith only [h0,mul_nonneg hc hx]

theorem selective_child {z u v E Y : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : 2*v ≤ E) (hx : v+u/2 ≤ maxX .mixed)
    (p : Payoff true 0.516 z (v+u/2) Y) :
    ω .mixed z - (costs true z u v E+surcharge z) ≤ 3/4*cr .mixed*z*Y := by
  rw [add_comm (costs _ _ _ _ _),← sub_sub]
  apply charged (by norm_num [Admissible]) hz hz' hu hv hv' (cr_pos _) (by norm_num [cr]) p
  intro j l r y y0 y1
  exact (mixed_point y0).trans
    (mixed_scalar hz hz' y0 (y1.trans hx) (two:=false) (by simp [applies]) l r)

theorem mix_threshold :
    (Column.y:ℝ) ≤ threshold (Column.r0:ℝ) ∧ threshold (Column.r0:ℝ) ≤ 0.283 ∧
    pivot = ((Column.y:ℝ)+threshold (Column.r0:ℝ))/2 := by
  norm_num [threshold,Column.r0,Column.y,pivot]

theorem split_loss (z : ℝ) :
    chargeL .mixed z ≤ 0.29*(z-ω .mixed z) := by
  by_cases h : 0.45 < z
  · have h1 : min z (1-z) ≤ z := min_le_left _ _
    have h2 : τ z ≤ (1-z)*bStar := min_le_right _ _
    have h3 : chargeL .mixed z ≤ 0.026 := by unfold chargeL; split_ifs <;> norm_num
    simp only [ω,ite_true]
    norm_num [splitWeight]
    norm_num [bStar] at h2
    linarith only [h,h1,h2,h3]
  · rw [chargeL,ite_eq_left rfl,ite_eq_left (le_of_not_gt h)]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Stage.price_le .combined z))

theorem mixed_gap {e z u v : ℝ} (hu : u ≤ (Column.y:ℝ)) (hv : 2*v ≤ e)
    (hy : threshold (Column.r0:ℝ) ≤ e) :
    Stage.lossJ .combined z (v+u/2) ≤ (z-ω .mixed z)*(e-threshold (Column.r0:ℝ))/2 ∧
    Stage.lossL .combined z e ≤ 0.29*(e-threshold (Column.r0:ℝ))*(z-ω .mixed z) := by
  obtain ⟨_,hy',he⟩ := mix_threshold
  have hz : 0 ≤ z-ω .mixed z := sub_nonneg.mpr (Stage.price_le .combined _)
  have hh : max 0 (v+u/2-pivot) ≤ (e-threshold (Column.r0:ℝ))/2 :=
    max_le (by linarith) (by linarith)
  have hh' : max 0 (e-0.31) ≤ e-threshold (Column.r0:ℝ) := max_le (by linarith) (by linarith)
  simp only [Stage.lossJ,Stage.lossL,Stage.mix,charge,chargeJ,ite_true]
  constructor
  · exact (mul_le_mul_of_nonneg_left hh hz).trans_eq (by ring)
  · exact (mul_le_mul (split_loss z) hh' (le_max_left _ _)
        (mul_nonneg (by norm_num) hz)).trans_eq (by ring)

theorem mixed_no_gap {e z u v : ℝ} (hu : u ≤ (Column.y:ℝ)) (hv : 2*v ≤ e)
    (hy : e ≤ threshold (Column.r0:ℝ)) :
    Stage.lossJ .combined z (v+u/2) = 0 ∧ Stage.lossL .combined z e = 0 := by
  obtain ⟨_,hy',he⟩ := mix_threshold
  have h1 : v+u/2-pivot ≤ 0 := by linarith
  have h2 : e-0.31 ≤ 0 := by linarith
  simp only [Stage.lossJ,Stage.lossL,max_eq_left h1,max_eq_left h2,mul_zero,and_self]

end Reservations.Exterior.Controls.Region
