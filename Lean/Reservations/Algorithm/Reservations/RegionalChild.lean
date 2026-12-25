import Reservations.RegionalDeductions

/-!
# Child charges for the mixed, nonmixed and third rows
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def firstBase (z : ℝ) := τ z+extra z
def thirdBase (z : ℝ) := τ z+extra z-(z-τ z)/2

theorem reduced_false (z base x : ℝ) : reduced false z base x = base-(φ-1/2)*x := by
  simp [reduced,charge,s0]

theorem reduced_true (z x : ℝ) : reduced true z (ω .mixed z) x = price .mixed z x := by
  simp [reduced,price,charge,s0,Ω]
  ring

theorem charged {mix : Bool} {z e u v E Y base C : ℝ} (a : Admissible mix e)
    (hz : 0 < z) (hz' : z ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : 2*v ≤ E)
    (hc : 0 ≤ C) (hc' : C ≤ 14) (p : Payoff mix e z (v+u/2) Y)
    (s : ∀ j, 1 ≤ j → j ≤ 8 → ∀ y, 0 ≤ y → y ≤ v+u/2 →
      reduced mix z base y ≤ C*z*potential mix z e y j) :
    base-costs mix z u v E ≤ 3/4*C*z*Y := by
  obtain ⟨j,hj,h⟩ := p
  obtain ⟨l,r⟩ := mem_Icc.mp hj
  have hit : C*z*potential mix z e (v+u/2) j ≤ 3/4*C*z*Y := by
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hc hz.le)]
  apply deductions hz' hu hv' ((s j l r _ (by positivity) le_rfl).trans hit)
  intro h0 t t0 t1
  refine (s j l r _ (by linarith) (by linarith)).trans ?_
  exact (high_shift a h0 hz' hc hc' j _ t0).trans (add_le_add hit le_rfl)

theorem child_first {z u v E Y : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : 2*v ≤ E) (hx : v+u/2 ≤ 2/3)
    (p : Payoff false 0.53 z (v+u/2) Y) :
    τ z+extra z-costs false z u v E ≤ 3/4*cr .first*z*Y := by
  apply charged (by norm_num [Admissible]) hz hz' hu hv hv' (cr_pos _) (by norm_num [cr]) p
  intro j l r y y0 y1
  rw [reduced_false]
  exact first_scalar hz hz' y0 (y1.trans hx) l r

theorem third_upper {e : ℝ} (_he : 1 ≤ e) (he' : e ≤ 2) : thirdRate e ≤ 14 := by
  have hh : 1 ≤ cr .high/cr .low := by norm_num [cr]
  have h : 1 ≤ thirdFactor e := by
    unfold thirdFactor
    linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr he')]
  rw [thirdRate,div_le_iff₀ (by linarith only [h])]
  linarith only [h,show cr .high ≤ 14 by norm_num [cr]]

theorem child_third {z u v E Y : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : 2*v ≤ E) (hx : v+u/2 ≤ 7/6)
    (he : 1 ≤ E) (he' : E ≤ 2)
    (p : Payoff false (thirdBeta E) z (v+u/2) Y) :
    thirdBase z-costs false z u v E ≤ 3/4*thirdRate E*z*Y := by
  have a : Admissible false (thirdBeta E) :=
    ⟨fun h => (Bool.false_ne_true h).elim,fun _ => third_beta_bounds he he'⟩
  apply charged a hz hz' hu hv hv' (third_nonneg he he') (third_upper he he') p
  intro j l r y y0 y1
  rw [reduced_false]
  exact third_scalar he he' hz hz' y0 (y1.trans hx) l r

theorem mixed_cap {z : ℝ} (hz : 0.94 < z) :
    factor .mixed z = 1 ∧ capPrice .mixed z = 0 := by
  unfold factor capPrice
  simp only [ite_true]
  split_ifs <;> first | exact ⟨rfl,rfl⟩ | exfalso; linarith

theorem child_mixed {z u v E Y : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : 2*v ≤ E) (hx : v+u/2 ≤ maxX .mixed)
    (p : Payoff true 0.516 z (v+u/2) Y) (hY : 0 ≤ Y) :
    ω .mixed z-costs true z u v E ≤ 3/4*(cr .mixed/0.9661)*z*Y := by
  have hh : reduced true z (ω .mixed z) (v+u/2) ≤ 3/4*(cr .mixed/0.9661)*z*Y := by
    rw [reduced_true]
    exact p.ordinary hz hz' (by positivity) hx hY
  apply deductions hz' hu hv' hh
  intro h0 t t0 t1
  obtain ⟨j,hj,h⟩ := p
  obtain ⟨l,r⟩ := mem_Icc.mp hj
  obtain ⟨a,d⟩ := mixed_cap h0
  have paid := mixed_scalar hz hz' (by linarith : 0 ≤ v+u/2-t) (by linarith)
    (two:=false) (by simp [applies]) l r
  simp only [demand,Bool.false_eq_true,ite_false,a,d,one_mul,zero_mul,add_zero] at paid
  rw [reduced_true]
  have hit : cr .mixed*z*potential true z 0.516 (v+u/2) j ≤ 3/4*(cr .mixed/0.9661)*z*Y := by
    have rate : cr .mixed ≤ cr .mixed/0.9661 := by norm_num [cr]
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (cr_pos .mixed) hz.le),
      mul_le_mul_of_nonneg_right rate (mul_nonneg hz.le hY)]
  exact paid.trans ((high_shift (by norm_num [Admissible]) h0 hz' (cr_pos .mixed)
    (by norm_num [cr]) j (v+u/2) t0).trans (add_le_add hit le_rfl))

end Reservations.Exterior.Controls.Region
