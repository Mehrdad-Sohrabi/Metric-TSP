import Reservations.CloudWallMargin

/-! Small off-pole shares with X ≤ 0.30 require no incoming deduction:
a uniform lower bound on all eight regional secants suffices. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

private theorem secant_low {w U V : ℝ} (hw : 0.71 ≤ w) (hw' : w ≤ 1)
    (hu : 0.75 ≤ U) (hv : U ≤ V) (hv' : V ≤ 1) {j : ℕ} (hj : 1 ≤ j) :
    Score.slope (Score.score w ρ 1 U V δ V) j ≤ 0.0311*V + 0.00001 := by
  have n : (1:ℝ) ≤ j := by exact_mod_cast hj
  have p : 0 ≤ U := by linarith only [hu]
  have q : 0 ≤ V := p.trans hv
  have h : 2*w-4*ρ*j ≤ g (2*w-4*ρ*j) := by
    unfold g
    rcases le_total (2*w-4*ρ*j) 0 with h|h
    · rw [max_eq_left h,max_eq_right (by linarith)]
      linarith
    rw [max_eq_right h,max_eq_left (by linarith)]; linarith
  have h1 := mul_le_mul_of_nonneg_left h p
  have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 (w-4*ρ*j-ρ/1000000)) (sub_nonneg.mpr hv)
  have h3 := mul_nonneg q (le_max_left 0 (w-2*ρ*j))
  have h4 := mul_le_of_le_one_right q hw'
  have h5 := mul_nonneg q (show 0 ≤ (j:ℝ) by linarith)
  rw [Score.slope,div_le_iff₀ (by linarith)]
  simp only [Score.score,Score.z9,Score.z7,show j ≠ 0 by omega,ite_false,ite_true,Nat.cast_zero,mul_zero,sub_zero,
    max_eq_right (show 0 ≤ w by linarith),max_eq_right (show 0 ≤ w-ρ/1000000 by unfold ρ;linarith)]
  unfold ρ at h1 h2 h3 ⊢
  unfold δ
  linarith only [h1,h2,h3,h4,h5,q,p,hv',n]

private theorem estimate_low {w U V X : ℝ} (hw : 0.71 ≤ w) (hw' : w ≤ 1)
    (hu : 0.75 ≤ U) (hv : U ≤ V) (vl : 0.85 ≤ V) (hv' : V ≤ 1)
    (hx : 0 ≤ X) (hx' : X ≤ 0.30) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ cr .mixed * Score.estimate (Score.score w ρ 1 U V δ V) (w+X) j := by
  have zero : 0.107 * ((U+V)*w) - 0.000001 ≤ Score.score w ρ 1 U V δ V 0 := by
    simp only [Score.score,Score.z9,Score.z7,ite_true,Nat.cast_zero,mul_zero,sub_zero,
      max_eq_right (show 0 ≤ w by linarith),max_eq_right (show 0 ≤ w-ρ/1000000 by unfold ρ;linarith)]
    unfold ρ δ
    have h1 : 0 ≤ U*w := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ V*w := mul_nonneg (by linarith) (by linarith)
    linarith only [h1,h2,hv,hv']
  have lm : 0 ≤ Trials.line (w+X) := by unfold Trials.line;linarith
  have lr : 0 ≤ 1-Trials.line (w+X) := by unfold Trials.line;linarith
  have lo := mul_le_mul_of_nonneg_left (secant_low hw hw' hu hv hv' hj) lr
  have hi := mul_le_mul_of_nonneg_left (secant_low hw hw' hu hv hv' (le_refl 1)) lm
  have both := mul_le_mul_of_nonneg_left (add_le_add lo hi) (show 0 ≤ w+X by linarith)
  have p := mul_le_mul_of_nonneg_right hu (show 0 ≤ w by linarith)
  have q := mul_le_mul_of_nonneg_right vl (show 0 ≤ 0.107*w-0.0311*(w+X) by linarith)
  unfold Score.estimate cr
  linarith only [zero,both,p,q,hw,hw',hx']

theorem small_mass {b X Y : ℝ} (hb : 0 < b) (hi : b ≤ 0.29) (hx : 0 ≤ X)
    (hx' : X ≤ 0.30) (p : Payoff true 0.516 b X Y) : 1 ≤ 3/4*cr .mixed*Y := by
  have hh : α b = 1 := min_eq_left (by unfold Λ;linarith)
  have g : extraG true b = 0.29*b := by
    norm_num [extraG,mixedG,tiny]
    rw [ite_eq_left (by linarith)]
    ring_nf; intro h;linarith
  have l : limit true b 0.516 = 0.999999-0.501*b := by simp [limit,Score.psi,γ];ring
  have q : lower true b 0.516 = (1-Λ*b)*(0.999999-0.226*b) := by
    rw [lower,upper,g];unfold Score.psi;ring
  have u : 0.75 ≤ lower true b 0.516 := by
    rw [q];unfold Λ;linarith only [hi,sq_nonneg b]
  have v : lower true b 0.516 ≤ limit true b 0.516 := by
    rw [q,l];unfold Λ;linarith only [hb,mul_nonneg hb.le (sub_nonneg.mpr hi)]
  obtain ⟨j,mj,hj⟩ := p
  rw [potential,ite_eq_left (by linarith),profile,hh,fallback,ite_eq_left (by linarith)] at hj
  have low := estimate_low (by linarith : 0.71 ≤ 1-b) (by linarith) u v (by rw [l];linarith)
    (by rw [l];linarith) hx hx' (mem_Icc.mp mj).1
  linarith only [low,mul_le_mul_of_nonneg_left hj (cr_pos .mixed)]

end Reservations.Exterior.Controls.Region
#print axioms Reservations.Exterior.Controls.Region.small_mass
