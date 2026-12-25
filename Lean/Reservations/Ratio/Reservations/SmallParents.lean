import Reservations.TinyShares

/-!
# Shifting the incoming loss for small parent excess
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def shifted (v : ℝ) := max 0 (v-(Column.y0:ℝ)/2)

theorem shifted_bounds {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ shifted v ∧ shifted v ≤ v ∧ v-shifted v ≤ 0.00455 := by
  have hy : 0 ≤ (Column.y0:ℝ) ∧ (Column.y0:ℝ)/2 ≤ 0.00455 := by norm_num [Column.y0]
  exact ⟨le_max_left _ _,max_le hv (by linarith only [hy.1]),
    by unfold shifted; linarith only [hy.2,le_max_right 0 (v-(Column.y0:ℝ)/2)]⟩

theorem high_floor (mix : Bool) {z x : ℝ} (hz : 0.95 < z) (hz' : z ≤ 1)
    (hx : x ≤ 0.154) (j : ℕ) :
    0.25*(1-z) ≤ smallRate mix*z*potential mix z (smallPenalty mix) x j := by
  let e := smallPenalty mix
  have z0 : 0 ≤ z := by linarith only [hz]
  have w0 : 0 ≤ 1-z := sub_nonneg.mpr hz'
  have a : e ≤ 0.53 := by cases mix <;> norm_num [e,smallPenalty]
  have b0 : 0.46 ≤ Score.psi z e := by
    unfold Score.psi
    linarith only [mul_le_mul a hz' z0 (by norm_num)]
  have g := (high_g_range mix (by linarith : 0.94 < z) hz').1
  have sn : 0.49 ≤ upper mix z e := by unfold upper; linarith only [b0,g]
  have s : 0 ≤ upper mix z e := by linarith only [sn]
  have u : 0 ≤ lower mix z e := mul_nonneg (by unfold Λ; linarith) s
  have v : 0.41 ≤ strongFallback mix z e := by
    have q : 0.85 ≤ 1-0.145*z^2 := by linarith only [pow_le_pow_left₀ z0 hz' 2]
    unfold strongFallback
    linarith only [mul_le_mul q sn (by norm_num) (by linarith only [q])]
  have r0 : 0 ≤ γ mix z := by unfold γ; split_ifs <;> norm_num
  have r : 0.45 ≤ limit mix z e := by unfold limit; linarith only [b0,mul_nonneg r0 z0]
  have o := mul_le_mul r (show 0.796 ≤ 1-(1-z+x) by linarith) (by norm_num)
    (by linarith only [r])
  have n := mul_le_mul v (show 0.642 ≤ 1-2*(1-z+x)+(1-z) by linarith) (by norm_num)
    (by linarith only [v])
  have k := mul_nonneg (mul_nonneg u (show 0 ≤ Λ by norm_num [Λ]))
    (show 0 ≤ 0.96-1.6*(1-z)-3.2*x by linarith)
  have floor : 0.027*(1-z) ≤ potential mix z e x j := by
    rw [potential,ite_eq_right (by linarith)]
    unfold Score.highBound δ
    linarith only [mul_le_mul_of_nonneg_left o w0,mul_le_mul_of_nonneg_left n w0,
      mul_nonneg w0 k,w0]
  have rate := (small_bounds mix).1
  have m := mul_le_mul rate hz.le (by norm_num) (by linarith only [rate])
  have p := mul_le_mul m floor (by positivity) (by linarith only [m])
  change 0.25*(1-z) ≤ smallRate mix*z*potential mix z e x j
  linarith only [p,w0]

theorem shifted_payoff (mix : Bool) {z u v Y : ℝ} (hz : 0.95 < z) (hz' : z ≤ 1)
    (hv : 0 ≤ v) (hm : v+u/2 ≤ 0.154) (p : Payoff mix (smallPenalty mix) z (v+u/2) Y) :
    Payoff mix (smallPenalty mix) z (shifted v+u/2) (1.1*Y) := by
  obtain ⟨j,hj,hh⟩ := p
  obtain ⟨_,l,r⟩ := shifted_bounds hv
  obtain ⟨c0,c1⟩ := small_bounds mix
  have c : 0 ≤ smallRate mix := by linarith only [c0]
  have h := high_shift (small_admissible mix) (by linarith only [hz] : 0.94 < z)
    hz' c c1 j (v+u/2) (sub_nonneg.mpr l)
  rw [show v+u/2-(v-shifted v) = shifted v+u/2 by ring] at h
  have f := high_floor mix hz hz' (show shifted v+u/2 ≤ 0.154 by linarith) j
  refine ⟨j,hj,?_⟩
  have pos : 0 < smallRate mix*z := mul_pos (by linarith only [c0]) (by linarith only [hz])
  apply le_of_mul_le_mul_left _ pos
  linarith only [h,f,mul_le_mul_of_nonneg_left hh pos.le,
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hz'),hz']

theorem middle_weight (mix : Bool) {z : ℝ} (hz : 0.025 ≤ z) (hz' : z ≤ 0.95) :
    0.025 ≤ smallWeight mix z := by
  have b : 0.55 ≤ bStar := by norm_num [bStar]
  have t : 0.025 ≤ τ z := le_min hz
    (by linarith only [hz',mul_le_mul_of_nonneg_left b (show 0 ≤ 1-z by linarith)])
  cases mix
  · exact t
  · have a : 0 ≤ splitWeight := by norm_num [splitWeight]
    have d : 0 ≤ 1-splitWeight := by norm_num [splitWeight]
    have u : 0.025 ≤ min z (1-z) := le_min hz (by linarith)
    simp only [smallWeight,ω,ite_true]
    linarith only [mul_le_mul_of_nonneg_left t a,mul_le_mul_of_nonneg_left u d]

theorem small_actual (mix : Bool) {z u v Y : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : v+u/2 ≤ 0.154) (p : Payoff mix (smallPenalty mix) z (v+u/2) Y)
    (hY : 0 ≤ Y) : smallWeight mix z-s0*(v+u/2) ≤ 3/4*smallRate mix*z*Y := by
  have lo : 0 ≤ v+u/2 := by linarith
  cases mix
  · have h := Payoff.first (z:=z) (x:=v+u/2) (Y:=Y) p hz hz' lo (by linarith only [hm])
    have a : 0 ≤ extra z := by unfold extra; positivity
    change τ z-(φ-1/2)*(v+u/2) ≤ 3/4*cr .first*z*Y
    linarith only [h,a]
  · have mx : 0.154 ≤ maxX .mixed := by norm_num [maxX]
    have h := Payoff.ordinary (z:=z) (x:=v+u/2) (Y:=Y) p hz hz' lo (hm.trans mx) hY
    have a : v+u/2 ≤ pivot := by unfold pivot; linarith only [hm]
    simp only [price,Ω,max_eq_left (sub_nonpos.mpr a),
      max_eq_left (show 2*(v+u/2)-0.33 ≤ 0 by linarith only [hm]),mul_zero,sub_zero] at h
    exact h

end Reservations.Exterior.Controls.Region
