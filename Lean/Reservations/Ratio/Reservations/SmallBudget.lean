import Reservations.SmallParents

/-!
# Paying the reduced incoming and child charges at excess at most 0.020
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem small_up_to_fee (mix : Bool) {z u : ℝ} (hz : z ≤ 0.95) (_hu : 0 ≤ u) :
    s0*u/2 ≤ fee mix z u := by
  have h : s0 ≤ 2.5*(1-z) := by unfold s0 φ; linarith
  have a : s0 ≤ 2*(Column.toll:ℝ) := by norm_num [s0,φ,Column.toll]
  have x : 0 ≤ (if 0 < charge mix z then (0.04:ℝ)*max 0 (u-0.02) else 0) :=
    ite_nonneg (by positivity) le_rfl
  unfold fee
  rw [min_eq_left h]
  rcases le_total u (Column.fixed:ℝ) with e|e
  · rw [min_eq_left e,max_eq_left (sub_nonpos.mpr e)]
    linarith only [x]
  · rw [min_eq_right e,max_eq_right (sub_nonneg.mpr e)]
    linarith only [x,mul_le_mul_of_nonneg_right a (sub_nonneg.mpr e)]

theorem small_limit {u v E : ℝ} (he : E ≤ 0.020) (hu : u ≤ (Column.y:ℝ)) (hv : 2*v ≤ E) :
    v+u/2 ≤ 0.154 := by
  norm_num [Column.y] at hu
  linarith

theorem small_vanish (mix : Bool) {z u v E : ℝ} (he : E ≤ 0.020) (hu : u ≤ (Column.y:ℝ))
    (hv : 2*v ≤ E) :
    costs mix z u v E = s0*v+fee mix z u := by
  have h : v+u/2 ≤ pivot := by
    apply le_trans (small_limit he hu hv)
    norm_num [pivot]
  rw [costs,max_eq_left (sub_nonpos.mpr h),max_eq_left (by linarith only [he])]
  ring

theorem shifted_small (mix : Bool) {z u v E Y : ℝ} (hz : 0.95 < z) (hz' : z ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ (Column.y:ℝ)) (hv : 0 ≤ v) (hv' : 2*v ≤ E)
    (he : E ≤ 0.020) (p : Payoff mix (smallPenalty mix) z (v+u/2) Y)
    (hY : 0 ≤ Y) :
    smallWeight mix z-s0*shifted v-fee mix z u ≤ 3/4*(1.1*smallRate mix)*z*Y := by
  have h := shifted_payoff mix hz hz' hv (small_limit he hu' hv') p
  obtain ⟨v0,v1,_⟩ := shifted_bounds hv
  have v2 : 2*shifted v ≤ E := by linarith
  have hx := small_limit he hu' v2
  have z0 : 0 < z := by linarith
  cases mix
  · have d := child_first (Y:=1.1*Y) z0 hz' hu v0 v2 (by linarith only [hx]) h
    rw [small_vanish false he hu' v2] at d
    have g : 0 ≤ extra z := by unfold extra; positivity
    change τ z-s0*shifted v-fee false z u ≤ 3/4*(1.1*cr .first)*z*Y
    linarith only [d,g]
  · have d := child_mixed (Y:=1.1*Y) z0 hz' hu v0 v2
      (hx.trans (by norm_num [maxX])) h (by positivity)
    rw [small_vanish true he hu' v2] at d
    change ω .mixed z-s0*shifted v-fee true z u ≤ 3/4*(1.1*(cr .mixed/0.9661))*z*Y
    linarith only [d]

theorem small_child (mix : Bool) {z u v E Y : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ (Column.y:ℝ)) (hv : 0 ≤ v) (hv' : 2*v ≤ E)
    (he : E ≤ 0.020) (p : Payoff mix (smallPenalty mix) z (v+u/2) Y)
    (hY : 0 ≤ Y) :
    smallWeight mix z-s0*shifted v-fee mix z u ≤ 3/4*(1.1*smallRate mix)*z*Y := by
  rcases lt_or_ge 0.95 z with a|a
  · exact shifted_small mix a hz' hu hu' hv hv' he p hY
  have x := small_limit he hu' hv'
  have fee0 := small_up_to_fee mix a hu
  have s : 0 ≤ s0 := by norm_num [s0,φ]
  obtain ⟨h0,_,hd⟩ := shifted_bounds hv
  rcases lt_or_ge z 0.025 with t|t
  · obtain ⟨j,hj,jp⟩ := p
    have j1 := (mem_Icc.mp hj).1
    have y : 0.10 ≤ 3/4*Y := (tiny_secant mix hz t (by linarith) x j1).trans jp
    have c := (small_bounds mix).1
    have r := mul_le_mul c y (by norm_num) (by linarith only [c])
    have w : smallWeight mix z ≤ z := by
      cases mix
      · exact min_le_left _ _
      · exact Stage.price_le .combined z
    linarith only [mul_le_mul_of_nonneg_left r hz.le,w,hz,mul_nonneg s h0,fee0,mul_nonneg s hu]
  · have z1 := middle_weight mix t a
    have h := small_actual mix hz hz' hu hv x p hY
    have ss : s0 ≤ 0.125 := by norm_num [s0,φ]
    have f := mul_le_mul_of_nonneg_left (show v+u/2+10*(v-shifted v) ≤ 0.1995 by
      linarith only [x,hd]) s
    linarith only [f,ss,h,z1,fee0]

theorem shifted_total {I : Type} (S : Finset I) (v : I → ℝ) {E : ℝ}
    (hv : ∀ i ∈ S, 0 ≤ v i ∧ 2*v i ≤ E) (h : ∑ i ∈ S, v i ≤ E) :
    ∑ i ∈ S, shifted (v i) ≤ max 0 (E-Column.y0) := by
  rcases le_total E (Column.y0:ℝ) with a|a
  · rw [max_eq_left (sub_nonpos.mpr a)]
    exact sum_nonpos fun i hi => max_le le_rfl (by linarith only [a,(hv i hi).2])
  have y : 0 < (Column.y0:ℝ) := by norm_num [Column.y0]
  have p := y.trans_le a
  rw [max_eq_right (sub_nonneg.mpr a)]
  apply le_of_mul_le_mul_left _ p
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr a))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  unfold shifted
  rw [mul_max_of_nonneg _ _ p.le,mul_zero]
  exact max_le (mul_nonneg (hv i hi).1 (sub_nonneg.mpr a))
    (by linarith only [mul_le_mul_of_nonneg_left (hv i hi).2 y.le])

end Reservations.Exterior.Controls.Region
