import Reservations.SmallRegion

/-!
# Nonmixed prices at all parent excesses

The first and last comparison are scaled with the two different
parameters from the paper. In the last comparison the Score.scale is at
most two thirds, which absorbs the change in the child weights.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Score
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def lateRate (e : ℝ) := (Column.rB:ℝ)*thirdFactor e

def phiBill (e : ℝ) :=
  if e ≤ 0.020 then earlyPrice e
  else if e ≤ (Column.y:ℝ) then φ*e
  else if e ≤ 1 then max (φ*e) (regionPrice (Column.rH:ℝ) e φ)
  else if e < 2 then max (φ*e) (regionPrice (lateRate e) e φ) else 2+e

theorem phiBill_at_zero : phiBill 0 = 0 := by norm_num [phiBill,earlyPrice,Column.y0]

theorem bill_half {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 0.020) : e/2 ≤ phiBill e := by
  have h : 0 ≤ s0 := by norm_num [s0,φ]
  rw [phiBill,ite_eq_left he',earlyPrice]
  have hh := mul_le_mul_of_nonneg_left (min_le_left e (Column.y0:ℝ)) h
  unfold s0 at *
  linarith only [hh]

theorem early_scale {e : ℝ} (he : 0 ≤ e) (hy : e ≤ (Column.y:ℝ)) :
    1 ≤ Score.scale (Column.rH:ℝ) e := by
  rw [Score.scale,le_div_iff₀ (by linarith)]
  norm_num [Column.rH,Column.y] at hy ⊢
  linarith

theorem late_bounds {e : ℝ} (h1 : 1 ≤ e) (h2 : e ≤ 2) :
    0 ≤ lateRate e ∧ lateRate e ≤ 10/3 ∧ Score.scale (lateRate e) e ≤ 2/3 := by
  have h : 0 ≤ lateRate e := mul_nonneg (by norm_num [Column.rB]) (third_pos h1 h2).le
  have h' : lateRate e ≤ 10/3 := by
    norm_num [lateRate,thirdFactor,cr,Column.rB]
    linarith only [h1]
  refine ⟨h,h',?_⟩
  rw [Score.scale,div_le_iff₀ (by linarith)]
  linarith only [h1,mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr h2)]

theorem nonmixed_first {e A D q : ℝ} (h : 0.020 < e) (he : e ≤ 1)
    (ha : A ≤ 2+e) (hd : 0 ≤ D) (hq : 0 ≤ q)
    (bound : Score.scale (Column.rH:ℝ) e*(A-e/2-(s0*e+D)) ≤
      (Column.rH:ℝ)*(3/4*cr .first*q)) :
    A ≤ (Column.rH:ℝ)*(3/4*cr .first*q)+phiBill e+D := by
  rw [phiBill,ite_eq_right (not_le_of_gt h)]
  have hn : 0 ≤ e := by linarith
  have hn' : 0 ≤ (Column.rH:ℝ)*(3/4*cr .first*q) :=
    mul_nonneg (by norm_num [Column.rH]) (mul_nonneg
      (mul_nonneg (by norm_num) (cr_pos .first)) hq)
  rw [← sub_sub] at bound
  by_cases hy : e ≤ (Column.y:ℝ)
  · rw [ite_eq_left hy]
    have h1 := spend_full (early_scale hn hy) hn' bound
    unfold s0 at h1
    linarith
  rw [ite_eq_right hy,ite_eq_left he]
  rcases le_total 1 (Score.scale (Column.rH:ℝ) e) with hs|hs
  · have h1 := spend_full hs hn' bound
    unfold s0 at h1
    linarith only [h1,le_max_left (φ*e) (regionPrice (Column.rH:ℝ) e φ)]
  · have hs' : 0 ≤ Score.scale (Column.rH:ℝ) e := by
      exact div_nonneg (mul_nonneg (by norm_num [Column.rH]) (by linarith)) (by linarith)
    have heq : A-e/2-s0*e-D = A-e/2-(φ-1/2)*e-D-0-0 := by unfold s0; ring
    rw [heq] at bound
    have hh := saving (φ := φ) hs hd bound
    linarith only [hh,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ha),
      le_max_right (φ*e) (regionPrice (Column.rH:ℝ) e φ)]

theorem nonmixed_last {e A A' D q : ℝ} (he : 1 < e) (he' : e < 2)
    (ha : A ≤ 2+e) (hA : A-(2+e-A)/2 ≤ A') (hd : 0 ≤ D)
    (bound : Score.scale (lateRate e) e*(A'-e/2-(s0*e+D)) ≤
      lateRate e*(3/4*thirdRate e*q)) :
    A ≤ (Column.rB:ℝ)*(3/4*cr .high*q)+phiBill e+D := by
  have hy : (Column.y:ℝ) < e := by norm_num [Column.y]; linarith
  rw [phiBill,ite_eq_right (by linarith : ¬e ≤ 0.020),ite_eq_right (not_le_of_gt hy),
    ite_eq_right (not_le_of_gt he),ite_eq_left he']
  obtain ⟨hr,_,hr'⟩ := late_bounds he.le he'.le
  have hh : 0 ≤ Score.scale (lateRate e) e :=
    div_nonneg (mul_nonneg hr (by linarith)) (by linarith)
  have eq : lateRate e*(3/4*thirdRate e*q) = (Column.rB:ℝ)*(3/4*cr .high*q) := by
    have h1 := third_pos he.le he'.le
    unfold lateRate thirdRate
    field_simp
  rw [eq,← sub_sub] at bound
  have h := third_row (φ := φ) hh hr' hd ha hA bound
  linarith only [h,le_max_right (φ*e) (regionPrice (lateRate e) e φ)]

theorem common_rate :
    (Column.cQ:ℝ)*(3/4*cr .first*Column.rH) ≤ (Column.extCost:ℝ) ∧
    (Column.cQ:ℝ)*(3/4*cr .high*Column.rB) ≤ (Column.extCost:ℝ) ∧
    (Column.cStar:ℝ)*(3/4*cr .mixed*Column.r0) ≤ (Column.extCost:ℝ) := by
  norm_num [cr,Column.cQ,Column.rH,Column.rB,Column.r0,Column.extCost,Column.cStar,
    Column.mu,Column.rho,Column.gamma,Column.J,Column.p,Column.t,Column.C]

end Reservations.Exterior.Controls.Region
