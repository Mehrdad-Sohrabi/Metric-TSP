import Reservations.Incoming

/-!
# The ends of the share interval for small parent excess

For shares at most 0.025 the direct comparison holds on each of the
eight secants, so the same payment lemma can be used at all shares.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Score Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def smallPenalty (mix : Bool) := if mix then (0.516:ℝ) else 0.53
def smallRate (mix : Bool) := if mix then cr .mixed/0.9661 else cr .first
def smallWeight (mix : Bool) (z : ℝ) := if mix then ω .mixed z else τ z

theorem small_admissible (mix : Bool) : Admissible mix (smallPenalty mix) := by
  cases mix <;> norm_num [Admissible,smallPenalty]

theorem small_bounds (mix : Bool) : 10 ≤ smallRate mix ∧ smallRate mix ≤ 14 := by
  cases mix <;> norm_num [smallRate,cr]

theorem tiny_bounds (mix : Bool) {z : ℝ} (hz : 0 < z) (hz' : z < 0.025) :
    let e := smallPenalty mix
    α z = 1 ∧ 0.975 ≤ 1-z ∧ 0.95 ≤ lower mix z e ∧
    lower mix z e ≤ fallback mix z e ∧ fallback mix z e = limit mix z e ∧
    0.98 ≤ limit mix z e ∧ limit mix z e ≤ 1 := by
  intro e
  have h : extraG mix z = 0.29*z := by
    cases mix
    · norm_num [extraG,plainG,tiny]
      rw [ite_eq_left (by linarith)]
      intro h; exfalso; linarith only [h,hz']
    · norm_num [extraG,mixedG,tiny]
      rw [ite_eq_left (by linarith)]
      intro h; exfalso; linarith only [h,hz']
  have a : γ mix z ≤ 0.015 := by
    cases mix
    · rw [γ,ite_eq_right (by decide),ite_eq_left (by linarith)]
      norm_num
    · exact le_rfl
  have p0 : 0.98 ≤ Score.psi z e := by
    have r : e ≤ 0.53 := by cases mix <;> norm_num [e,smallPenalty]
    unfold Score.psi
    linarith only [hz',mul_le_mul_of_nonneg_right r hz.le]
  have p1 : Score.psi z e + 0.516*z ≤ 1 := by
    have r : 0.516 ≤ e := (admissible_rate (small_admissible mix)).1
    unfold Score.psi
    linarith only [mul_le_mul_of_nonneg_right r hz.le]
  have a0 : 0 ≤ γ mix z := by unfold γ; split_ifs <;> norm_num
  have s0 : 0.98 ≤ upper mix z e := by unfold upper; linarith only [p0,h,hz]
  have u0 : 0.98 ≤ 1-Λ*z := by unfold Λ; linarith only [hz']
  have u1 : 0 ≤ 1-Λ*z := by linarith only [u0]
  have g : fallback mix z e = limit mix z e := by rw [fallback,ite_eq_left (by linarith)]
  have k : α z = 1 := by unfold α; rw [min_eq_left]; unfold Λ; linarith
  rw [g]
  refine ⟨k,by linarith,?_,?_,rfl,?_,?_⟩
  · unfold lower
    linarith only [mul_le_mul u0 s0 (by norm_num) u1]
  · have ll : 0.60 ≤ Λ := by norm_num [Λ]
    have w := mul_le_mul (mul_le_mul_of_nonneg_right ll hz.le) s0 (by norm_num)
      (mul_nonneg (by norm_num [Λ]) hz.le)
    unfold lower limit
    unfold upper at w ⊢
    linarith only [w,mul_nonneg a0 hz.le,h,hz]
  · unfold limit; linarith only [p0,mul_nonneg a0 hz.le]
  · unfold limit; linarith only [p1,mul_le_mul_of_nonneg_right a hz.le,hz]

theorem tiny_score {w u v : ℝ} (hw : 0.975 ≤ w) (hu : 0.95 ≤ u)
    (huv : u ≤ v) (hv : 0.98 ≤ v) (hv' : v ≤ 1) :
    let s := Score.score w ρ 1 u v δ v
    0.15 ≤ s 0 ∧ ∀ j : ℕ, 1 ≤ j → Score.slope s j ≤ 0.04 := by
  intro s
  have hr : 0 ≤ ρ := by norm_num [ρ]
  have hr' : ρ ≤ 0.075 := by norm_num [ρ]
  have un : 0 ≤ u := by linarith only [hu]
  have vn : 0 ≤ v := by linarith only [hv]
  have ee : 0 ≤ w-ρ/1000000 := by linarith only [hr',hw]
  have z0 : z7 w ρ 1 u v 0 = (u*(w-ρ/1000000)+v*w)/7 := by
    simp [z7,max_eq_right ee]
  have n0 : z9 w ρ 0 = 2*w/9 := by simp [z9,max_eq_right (by linarith : 0 ≤ w)]
  constructor
  · have h1 := mul_le_mul hv hw (by norm_num) vn
    have h2 := mul_le_mul hu (show 0.974 ≤ w-ρ/1000000 by linarith) (by norm_num) un
    unfold s Score.score
    rw [z0,n0]
    unfold δ
    linarith only [h1,h2]
  intro j hj
  have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from hj)
  have h1 : v*z9 w ρ 0-v*z9 w ρ j ≤ 0.30*j/9 := by
    rw [n0,z9]
    linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (w-2*ρ*j)) vn,
      mul_le_mul_of_nonneg_right (mul_le_mul hr' hv' vn (by norm_num)) jp.le]
  have h2 : z7 w ρ 1 u v 0-z7 w ρ 1 u v j ≤ 0.30*j/7 := by
    rw [z0,z7,ite_eq_right (show j ≠ 0 by omega)]
    have hg (t : ℝ) : t ≤ Score.g t := by
      unfold Score.g
      rcases le_total t 0 with h|h
      · rw [max_eq_left h,max_eq_right (by linarith)]; linarith
      · rw [max_eq_right h,max_eq_left (by linarith)]; linarith
    linarith only [mul_le_mul_of_nonneg_left (hg (2*w-4*ρ*j)) un,
      mul_le_mul_of_nonneg_left (le_max_right 0 (w-4*ρ*j-ρ/1000000)) (sub_nonneg.mpr huv),
      mul_nonneg hr (show 0 ≤ 2*u-v by linarith),
      mul_le_mul_of_nonneg_right (mul_le_mul hr' hv' vn (by norm_num)) jp.le]
  rw [Score.slope,div_le_iff₀ jp]
  unfold s Score.score δ
  linarith only [h1,h2,jp]

theorem tiny_secant (mix : Bool) {z x : ℝ} (hz : 0 < z) (hz' : z < 0.025)
    (hx : 0 ≤ x) (hx' : x ≤ 0.154) {j : ℕ} (hj : 1 ≤ j) :
    0.10 ≤ potential mix z (smallPenalty mix) x j := by
  obtain ⟨ha,hw,hu,huv,hb,hv,hv'⟩ := tiny_bounds mix hz hz'
  rw [hb] at huv
  obtain ⟨s0,s⟩ := tiny_score hw hu huv hv hv'
  let m := 1-z+x
  have m0 : 0 ≤ m := by unfold m; linarith
  have m1 : m ≤ 1.154 := by unfold m; linarith
  have l0 : 0 ≤ Trials.line m := by unfold Trials.line; linarith
  have l1 : Trials.line m ≤ 1 := by unfold Trials.line; linarith
  rw [potential,ite_eq_left (by linarith),profile,ha,hb,Score.estimate]
  have price := add_le_add (mul_le_mul_of_nonneg_left (s j hj) (sub_nonneg.mpr l1))
    (mul_le_mul_of_nonneg_left (s 1 le_rfl) l0)
  have paid := mul_le_mul_of_nonneg_left price m0
  unfold m at paid m1
  linarith only [s0,paid,m1]

end Reservations.Exterior.Controls.Region
