import Reservations.RegionalBenchmark

/-!
# Child and incoming deductions in the regional comparison
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Score Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def s0 := φ-1/2

def charge (mix : Bool) (z : ℝ) := if mix then chargeL .mixed z else 0

def fee (mix : Bool) (z u : ℝ) :=
  (Column.toll:ℝ)*max 0 (u-Column.fixed) +
  min s0 (2.5*(1-z))*min u (Column.fixed:ℝ)/2 +
  (if 0 < charge mix z then 0.04*max 0 (u-0.02) else 0)

def reduced (mix : Bool) (z base x : ℝ) :=
  base-s0*x-charge mix z*max 0 (2*x-0.33)-
  (if mix then chargeJ .mixed z else 0)*max 0 (x-pivot)

def costs (mix : Bool) (z u v e : ℝ) :=
  s0*v+fee mix z u+charge mix z*max 0 (e-0.31)+
  (if mix then chargeJ .mixed z else 0)*max 0 (v+u/2-pivot)

theorem charge_bounds (mix : Bool) (z : ℝ) :
    0 ≤ charge mix z ∧ charge mix z ≤ 0.026 := by
  unfold charge chargeL
  split_ifs <;> norm_num

theorem j_nonneg (z : ℝ) : 0 ≤ chargeJ .mixed z := by
  have a : 0 ≤ splitWeight := by norm_num [splitWeight]
  have b : 0 ≤ 1-splitWeight := by norm_num [splitWeight]
  simp only [chargeJ,ω,ite_true]
  linarith only [mul_le_mul_of_nonneg_left (show τ z ≤ z from min_le_left _ _) a,
    mul_le_mul_of_nonneg_left (min_le_left z (1-z)) b]

theorem separate_toll (mix : Bool) (z : ℝ) {u v e : ℝ} (hv : 2*v ≤ e) :
    charge mix z*max 0 (2*(v+u/2)-0.33) ≤
      (if 0 < charge mix z then 0.04*max 0 (u-0.02) else 0)+
        charge mix z*max 0 (e-0.31) := by
  obtain ⟨p,q⟩ := charge_bounds mix z
  rcases p.eq_or_lt with h|h
  · rw [← h]; simp
  rw [ite_eq_left h]
  have r : max 0 (2*(v+u/2)-0.33) ≤ max 0 (u-0.02)+max 0 (e-0.31) := by
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (by linarith only [hv,le_max_right 0 (u-0.02),le_max_right 0 (e-0.31)])
  linarith only [mul_le_mul_of_nonneg_left r p,mul_le_mul_of_nonneg_right q (le_max_left 0 (u-0.02)),
    le_max_left 0 (u-0.02)]

theorem deductions {mix : Bool} {z base u v e y : ℝ} (_hz : z ≤ 1)
    (hu : 0 ≤ u) (hv : 2*v ≤ e) (h : reduced mix z base (v+u/2) ≤ y)
    (shift : 0.94 < z → ∀ t, 0 ≤ t → t ≤ u/2 →
      reduced mix z base (v+u/2-t) ≤ y+2.5*(1-z)*t) :
    base-costs mix z u v e ≤ y := by
  have ht : s0 ≤ 2*(Column.toll:ℝ) := by norm_num [s0,φ,Column.toll]
  have pre := separate_toll (u:=u) mix z hv
  let d := min u (Column.fixed:ℝ)
  have d0 : 0 ≤ d := le_min hu (by norm_num [Column.fixed])
  have d1 : d ≤ u := min_le_left _ _
  have ud : u = max 0 (u-Column.fixed)+d := by
    unfold d
    rcases le_total u (Column.fixed:ℝ) with b|b
    · rw [max_eq_left (sub_nonpos.mpr b),min_eq_left b,zero_add]
    · rw [max_eq_right (sub_nonneg.mpr b),min_eq_right b,sub_add_cancel]
  have right : s0*u/2 ≤ (Column.toll:ℝ)*max 0 (u-Column.fixed)+s0*d/2 := by
    linarith only [mul_le_mul_of_nonneg_right ht (le_max_left 0 (u-Column.fixed)),
      congrArg (fun a => s0*a) ud]
  unfold costs fee
  rcases le_total s0 (2.5*(1-z)) with a|a
  · rw [min_eq_left a]
    unfold reduced at h
    linarith only [pre,right,h]
  rw [min_eq_right a]
  have h0 : 0.94 < z := by
    have hh : s0 ≤ 0.125 := by norm_num [s0,φ]
    linarith only [a,hh]
  have hr := shift h0 (d/2) (by linarith) (by linarith)
  have zero : charge mix z = 0 := by
    unfold charge chargeL
    simp only [ite_true]
    split_ifs <;> first | rfl | exfalso; linarith
  have jm : 0 ≤ (if mix then chargeJ .mixed z else 0) := ite_nonneg (j_nonneg _) le_rfl
  have cut : max 0 (v+u/2-d/2-pivot) ≤ max 0 (v+u/2-pivot) :=
    max_le_max le_rfl (by linarith)
  unfold reduced at hr
  rw [zero,zero_mul] at hr
  simp only [zero,lt_self_iff_false,ite_false,zero_mul]
  linarith only [hr,right,mul_le_mul_of_nonneg_left cut jm]

theorem high_g_range (mix : Bool) {z : ℝ} (hz : 0.94 < z) (hz' : z ≤ 1) :
    0.039 ≤ extraG mix z ∧ extraG mix z ≤ 0.079 := by
  cases mix
  · norm_num [extraG,plainG,tiny]
    split_ifs <;> constructor <;> linarith
  · rw [mixed_high_g (by linarith : 0.90 < z)]
    norm_num
    constructor <;> linarith

theorem high_limits {mix : Bool} {z e : ℝ} (a : Admissible mix e)
    (hz : 0.94 < z) (hz' : z ≤ 1) :
    limit mix z e ≤ 0.54 ∧ strongFallback mix z e ≤ 0.518 ∧ lower mix z e ≤ 0.254 := by
  have z0 : 0 ≤ z := by linarith only [hz]
  have h0 := mul_le_mul_of_nonneg_right (admissible_rate a).1 z0
  have p : Score.psi z e ≤ 0.515 := by unfold Score.psi; linarith only [h0,hz]
  have g : γ mix z ≤ 0.021 := by unfold γ; split_ifs <;> norm_num
  have s : upper mix z e ≤ 0.594 := by unfold upper; linarith only [p,(high_g_range mix hz hz').2]
  refine ⟨?_,?_,?_⟩
  · unfold limit
    linarith only [p,mul_le_mul g hz' z0 (by norm_num)]
  · have zz : 0 ≤ 1-0.145*z^2 := by
      linarith only [pow_le_pow_left₀ z0 hz' 2]
    unfold strongFallback
    linarith only [mul_le_mul_of_nonneg_left s zz,pow_le_pow_left₀ (by norm_num) hz.le 2]
  · have zz : 0 ≤ 1-Λ*z := by unfold Λ; linarith
    unfold lower
    have h := mul_le_mul_of_nonneg_left s zz
    unfold Λ at h ⊢
    linarith only [h,hz]

def dropRate (mix : Bool) (z e : ℝ) :=
  (1-δ)*2*limit mix z e/9 +
    δ*(2*strongFallback mix z e + 3.2*lower mix z e*Λ)/7

theorem drop_bound {mix : Bool} {z e C : ℝ} (a : Admissible mix e)
    (hz : 0.94 < z) (hz' : z ≤ 1) (hc : 0 ≤ C) (hc' : C ≤ 14) :
    (3/4*C*z)*dropRate mix z e ≤ 2.5 := by
  obtain ⟨u,v,w⟩ := high_limits a hz hz'
  have r : dropRate mix z e ≤ 0.23 := by
    unfold dropRate δ Λ
    linarith only [u,v,w]
  have z0 : 0 ≤ z := by linarith
  have k := mul_le_mul_of_nonneg_left r (show 0 ≤ (3:ℝ)/4*C*z by positivity)
  linarith only [k,mul_le_mul hc' hz' z0 (by norm_num)]

theorem high_shift {mix : Bool} {z e C : ℝ} (a : Admissible mix e)
    (hz : 0.94 < z) (hz' : z ≤ 1) (hc : 0 ≤ C) (hc' : C ≤ 14)
    (j : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    C*z*potential mix z e (x-t) j ≤ C*z*potential mix z e x j+2.5*(1-z)*t := by
  have h := mul_le_mul_of_nonneg_right (drop_bound a hz hz' hc hc')
    (mul_nonneg (sub_nonneg.mpr hz') ht)
  unfold dropRate at h
  simp only [potential,ite_eq_right (show ¬ z ≤ 0.934 by linarith),Score.highBound]
  linarith only [h]

end Reservations.Exterior.Controls.Region
