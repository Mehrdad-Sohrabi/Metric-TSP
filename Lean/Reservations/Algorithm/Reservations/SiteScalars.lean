import Reservations.SiteSum

/-!
# Scalar checks for medium sites and for two small members at high sites

The draft's §pair:proof, "Medium rates and two small members at high rates", reduces two of the
site classes of Prop. `pair:payment` to inequalities in the rate `z` and the member excesses.
This file proves them on the whole ranges, not only at the grid points listed in the draft.

* `scAllow z E` is the allowance `𝒟(z,E)`: `Grid.allowance` is `scAllow` at the site's rate and
  total excess plus the low-site fixed credit (`allowance_eq_scAllow`).
* `medium_check`: for `κ₀ ≤ z ≤ f_H`, `0 ≤ j ≤ y`, `0 ≤ e ≤ 1`,
  `a_z(2+2z+2θ+j+e) + S_b j + S e ≤ 𝒟(z,j+e) + min(1/2,2θc) + min(γ(1-z),c(1+κ₀)) - γj/2`
  with `a_z = c_Q α(z)`, `c = c_Q α(κ₀)` and the draft's exterior prices `S_b`, `S`.
* `twoSmall_check`: for `f_H ≤ z`, `0 ≤ E ≤ 2y`,
  `a_z(2+2z+2θ+E) + 2c_Qχ E ≤ 𝒟(z,E)`; this charges the members `2c_Qχ E`, which is the
  member charge `c_Qχ[e+min(e,2)]` summed over two small members, and is at least the draft's
  `S_b E` (`twoSmall_check_draft`).

All constants are the exact rationals of `Column`; the numerical inputs are finitely many
rational inequalities closed by the kernel.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 4000000

/-! ## Constants of the checks -/

/-- `q = θ/(1-θ)`. -/
def scQ : ℚ := theta/(1-theta)
/-- The head-table function `B_r(e) = 2+e-r(2-e)(2+(1-φ₀)e)/(4+e)`. -/
def scBr (r e : ℚ) : ℚ := 2+e-r*(2-e)*(2+(1-phi)*e)/(4+e)
/-- `S_m(e) = c_Q χ max(φ₀, B_{r_H}(e)/e) + γ/2`. -/
def scSm (e : ℚ) : ℚ := cQ*chi*max phi (scBr rH e/e) + gamma/2
/-- `S_b = c_Q χ φ₀`. -/
def scSb : ℚ := cQ*chi*phi
/-- `S_h = max(S_m(y), S_m(a_H))`. -/
def scSh : ℚ := max (scSm y) (scSm aH)
/-- `S = max(S_b, S_h-γ/2, S_m(1)-γ/2)`. -/
def scS : ℚ := max scSb (max (scSh-gamma/2) (scSm 1-gamma/2))

/-- `α(z) = min(1, qz/(1-z))`. -/
def scAlpha (z : ℝ) : ℝ := min 1 ((scQ:ℝ)*z/(1-z))

/-- The site score `(1+u)z - d_s(1+2z) - d_s E/2`. -/
def scScore (z E : ℝ) : ℝ := (1+(Column.u:ℝ))*z - (ds:ℝ)*(1+2*z) - (ds:ℝ)*E/2

/-- The draft's allowance `𝒟(z,E)`, exactly as `allowance` computes it without the
low-site fixed credit. -/
def scAllow (z E : ℝ) : ℝ :=
  ((Column.P:ℝ)*max (scScore z E) 0 - 24.55*max (-(scScore z E)) 0) + (Br:ℝ)*E
    + (rho:ℝ)/v*(1-z) + (A:ℝ)*min E (hp:ℝ) - PairBudget.fee -
    (pathPrice z + 2*(d:ℝ)*(1+z)) - (d:ℝ)*E

theorem allowance_eq_scAllow {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
    (L : D.Schedules hx) (i : Fin L.m) :
    allowance L i = scAllow (L.trial i).z (L.excess i) + Realized.lowAllowance L i := by
  simp only [allowance, scAllow, scScore, Bands.Schedules.payment, Bands.Schedules.score]

/-! ## Coefficients -/

def scFee : ℚ := (Column.P-3.74)*ds*hp
def scCr : ℚ := cQ*(scQ*k0/(1-k0))
def scCq : ℚ := cQ*scQ
def scC1 : ℚ := 2+2*theta

/-- Medium sites: the margin is `K₀ + K_z z + K_j j + K_e e` minus the increments. -/
def scKz : ℚ := Column.P*(1+Column.u) - 2*Column.P*ds + (1-rho)/v - 2*d - gamma
def scKj : ℚ := -(Column.P*ds/2) + Br - d - gamma/2 - scSb
def scKe : ℚ := -(Column.P*ds/2) + Br - d - scS
def scK0 : ℚ := -(Column.P*ds) - scFee - 2 - 2*d + 2*theta*scCr + gamma
def scMa0 : ℚ := scK0 + scKe
def scMa1 : ℚ := scKz - scK0 - scKe - scCq*(scC1+1)
def scMa2 : ℚ := scKz + 2*scCq

/-- High sites with two small members, below and above the jump at `1-θ`. -/
def scH0 : ℚ := -(Column.P*ds) + rho/v - scFee - 2 - (rho+B-B*(1-theta)/Column.h)/v - 2*d
def scHz : ℚ := Column.P*(1+Column.u) - 2*Column.P*ds + (1-rho-B/Column.h)/v - 2*d
def scHE : ℚ := -(Column.P*ds/2) + Br - d - 2*cQ*chi
def scG0 : ℚ := -(Column.P*ds) + rho/v - scFee - 2 - (rho+2*B-chi*B)/v - 2*d
def scGz : ℚ := Column.P*(1+Column.u) - 2*Column.P*ds + (1-rho)/v - 2*d
def scTa0 : ℚ := scH0 + 2*y*scHE
def scTa1 : ℚ := scHz - scH0 - 2*y*scHE - scCq*(scC1+2*y)
def scTa2 : ℚ := scHz + 2*scCq

theorem sc_medium_facts :
    k0 < fH ∧ fH < 1 ∧ fH + theta < 1 ∧ 0 < Column.h ∧ Column.h = 1-fH-theta ∧
    scQ*k0/(1-k0) ≤ 1 ∧ 2*theta*scCr ≤ 1/2 ∧ gamma*(1-k0) ≤ scCr*(1+k0) ∧ 0 ≤ gamma ∧
    0 ≤ 1+Column.u-2*ds ∧ 0 ≤ ds ∧ 0 ≤ (1+Column.u-2*ds)*k0-ds-ds*(y+1)/2 ∧
    0 ≤ A ∧ 0 ≤ hp ∧ 0 ≤ cQ ∧ 0 ≤ scQ ∧ 0 ≤ scMa2 ∧
    0 ≤ scMa0+scMa1*k0-scMa2*k0^2 ∧ 0 ≤ scMa0+scMa1*fH-scMa2*fH^2 ∧
    0 ≤ scKj+(-(scKj+scCq))*k0 ∧ 0 ≤ scKj+(-(scKj+scCq))*fH ∧
    0 ≤ -scKe+(scKe+scCq)*k0 ∧ 0 ≤ -scKe+(scKe+scCq)*fH ∧ 0 ≤ k0 ∧ 0 ≤ theta := by
  decide +kernel

theorem sc_high_facts :
    fH < 1/2 ∧ 1/2 < 1-theta ∧ 0 < Column.h ∧ Column.h = 1-fH-theta ∧
    0 ≤ (1+Column.u-2*ds)*fH-ds-ds*y ∧ 0 ≤ 1+Column.u-2*ds ∧ 0 ≤ ds ∧
    0 ≤ A ∧ 0 ≤ hp ∧ 0 ≤ cQ ∧ 0 ≤ scQ ∧ 0 ≤ scTa2 ∧
    0 ≤ scTa0+scTa1*fH-scTa2*fH^2 ∧ 0 ≤ scTa0+scTa1*(1/2)-scTa2*(1/2)^2 ∧
    0 ≤ -scHE+(scHE+scCq)*fH ∧ 0 ≤ -scHE+(scHE+scCq)*(1/2) ∧
    0 ≤ scHz-2*cQ ∧ scHE-cQ ≤ 0 ∧
    0 ≤ (scH0-cQ*scC1)+(scHz-2*cQ)*(1/2)+(scHE-cQ)*(2*y) ∧ 0 ≤ scGz-2*cQ ∧
    0 ≤ (scG0-cQ*scC1)+(scGz-2*cQ)*(1-theta)+(scHE-cQ)*(2*y) ∧
    0 ≤ y ∧ 0 ≤ fH ∧ 0 ≤ theta ∧ scSb ≤ 2*cQ*chi ∧ 0 ≤ chi := by
  decide +kernel

/-! ## Two interpolation lemmas -/

/-- A function affine in `z` that is nonnegative at both ends of an interval is nonnegative
on it. -/
theorem sc_lin {a b c0 c1 z : ℝ} (hab : a < b) (ha : a ≤ z) (hb : z ≤ b)
    (hA : 0 ≤ c0 + c1*a) (hB : 0 ≤ c0 + c1*b) : 0 ≤ c0 + c1*z := by
  have key : (b-a)*(c0 + c1*z) = (c0 + c1*a)*(b-z) + (c0 + c1*b)*(z-a) := by ring
  have h0 : 0 ≤ (b-a)*(c0 + c1*z) := by
    rw [key]
    exact add_nonneg (mul_nonneg hA (sub_nonneg.2 hb)) (mul_nonneg hB (sub_nonneg.2 ha))
  exact nonneg_of_mul_nonneg_right h0 (sub_pos.2 hab)

/-- A concave quadratic that is nonnegative at both ends of an interval is nonnegative on it. -/
theorem sc_quad {a b a0 a1 a2 z : ℝ} (hab : a < b) (ha : a ≤ z) (hb : z ≤ b) (h2 : 0 ≤ a2)
    (hA : 0 ≤ a0 + a1*a - a2*a^2) (hB : 0 ≤ a0 + a1*b - a2*b^2) :
    0 ≤ a0 + a1*z - a2*z^2 := by
  have key : (b-a)*(a0 + a1*z - a2*z^2) = (a0 + a1*a - a2*a^2)*(b-z) +
      (a0 + a1*b - a2*b^2)*(z-a) + a2*(b-a)*((z-a)*(b-z)) := by ring
  have h0 : 0 ≤ (b-a)*(a0 + a1*z - a2*z^2) := by
    rw [key]
    refine add_nonneg (add_nonneg (mul_nonneg hA (sub_nonneg.2 hb))
      (mul_nonneg hB (sub_nonneg.2 ha))) ?_
    exact mul_nonneg (mul_nonneg h2 (sub_nonneg.2 hab.le))
      (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb))
  exact nonneg_of_mul_nonneg_right h0 (sub_pos.2 hab)

theorem sc_le {a b : ℚ} (h : a ≤ b) : (a:ℝ) ≤ (b:ℝ) := Rat.cast_le.mpr h
theorem sc_lt {a b : ℚ} (h : a < b) : (a:ℝ) < (b:ℝ) := Rat.cast_lt.mpr h

theorem scFee_eq : PairBudget.fee = (scFee:ℝ) := by
  simp only [PairBudget.fee, PairBudget.M, scFee]
  push_cast
  ring

/-! ## Medium sites -/

/-- **Medium-rate check** (§pair:proof, "Medium rates"), on the whole range. -/
theorem medium_check {z j e : ℝ} (hz0 : (k0:ℝ) ≤ z) (hz1 : z ≤ (fH:ℝ)) (hj0 : 0 ≤ j)
    (hj1 : j ≤ (y:ℝ)) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (cQ:ℝ)*scAlpha z*(2+2*z+2*(theta:ℝ)+(j+e)) + (scSb:ℝ)*j + (scS:ℝ)*e ≤
      scAllow z (j+e) + min (1/2) (2*(theta:ℝ)*((cQ:ℝ)*scAlpha (k0:ℝ))) +
        min ((gamma:ℝ)*(1-z)) ((cQ:ℝ)*scAlpha (k0:ℝ)*(1+(k0:ℝ))) - (gamma:ℝ)*j/2 := by
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,
    f24,f25⟩ := sc_medium_facts
  have hk0f : (k0:ℝ) < (fH:ℝ) := by exact_mod_cast f1
  have hfH1 : (fH:ℝ) < 1 := by exact_mod_cast f2
  have hft : (fH:ℝ) + theta < 1 := by exact_mod_cast f3
  have hhpos : (0:ℝ) < Column.h := by exact_mod_cast f4
  have hh : (Column.h:ℝ) = 1-(fH:ℝ)-(theta:ℝ) := by exact_mod_cast f5
  have hk0 : (0:ℝ) ≤ k0 := by exact_mod_cast f24
  have hth : (0:ℝ) ≤ theta := by exact_mod_cast f25
  have hcQ : (0:ℝ) ≤ cQ := by exact_mod_cast f15
  have h1z : 0 < 1 - z := by linarith
  -- the constant `c = c_Q α(κ₀)`
  have hak : scAlpha (k0:ℝ) = (scQ:ℝ)*(k0:ℝ)/(1-(k0:ℝ)) := by
    unfold scAlpha
    exact min_eq_right (by exact_mod_cast f6)
  have hC : (cQ:ℝ)*scAlpha (k0:ℝ) = (scCr:ℝ) := by
    rw [hak]
    simp only [scCr]
    push_cast
    ring
  have hm1 : min (1/2:ℝ) (2*(theta:ℝ)*((cQ:ℝ)*scAlpha (k0:ℝ))) = 2*(theta:ℝ)*(scCr:ℝ) := by
    rw [hC]
    apply min_eq_right
    have g7 := sc_le f7
    push_cast at g7
    linarith
  have hm2 : min ((gamma:ℝ)*(1-z)) ((cQ:ℝ)*scAlpha (k0:ℝ)*(1+(k0:ℝ))) = (gamma:ℝ)*(1-z) := by
    rw [hC]
    apply min_eq_left
    have g0 : (0:ℝ) ≤ (gamma:ℝ) := by exact_mod_cast f9
    have g1 : (gamma:ℝ)*(1-(k0:ℝ)) ≤ (scCr:ℝ)*(1+(k0:ℝ)) := by exact_mod_cast f8
    have g2 := mul_le_mul_of_nonneg_left (show 1 - z ≤ 1 - (k0:ℝ) by linarith) g0
    linarith
  -- the path price below `1-θ` with the full deduction
  have hpath : pathPrice z = 2 + ((rho:ℝ)-z)/(v:ℝ) := by
    have m0 : max 0 (1-z-(theta:ℝ)) = 1-z-theta := max_eq_right (by linarith)
    have m1 : min 1 ((1-z-(theta:ℝ))/(Column.h:ℝ)) = 1 := by
      apply min_eq_left
      rw [le_div_iff₀ hhpos]
      linarith
    have m2 : ¬ (1-(theta:ℝ) ≤ z) := by
      intro hc
      linarith
    unfold pathPrice
    rw [m0, m1, ite_eq_right m2]
    ring
  -- the score is positive
  have hw : 0 ≤ scScore z (j+e) := by
    have g9 : (0:ℝ) ≤ 1+(Column.u:ℝ)-2*(ds:ℝ) := by exact_mod_cast f10
    have g10 : (0:ℝ) ≤ (ds:ℝ) := by exact_mod_cast f11
    have g11 : (0:ℝ) ≤ (1+(Column.u:ℝ)-2*(ds:ℝ))*(k0:ℝ)-ds-ds*((y:ℝ)+1)/2 := by
      exact_mod_cast f12
    have p1 := mul_nonneg g9 (sub_nonneg.2 hz0)
    have p2 := mul_nonneg g10 (show (0:ℝ) ≤ (y:ℝ)+1-(j+e) by linarith)
    unfold scScore
    linarith
  have hpay : (Column.P:ℝ)*max (scScore z (j+e)) 0 - 24.55*max (-(scScore z (j+e))) 0 =
      (Column.P:ℝ)*scScore z (j+e) := by
    rw [max_eq_left hw, max_eq_right (neg_nonpos.2 hw)]
    ring
  have hAmin : 0 ≤ (A:ℝ)*min (j+e) (hp:ℝ) :=
    mul_nonneg (by exact_mod_cast f13) (le_min (by linarith) (by exact_mod_cast f14))
  -- the margin as an affine function minus the increments
  have hrhs : scAllow z (j+e) + min (1/2) (2*(theta:ℝ)*((cQ:ℝ)*scAlpha (k0:ℝ))) +
        min ((gamma:ℝ)*(1-z)) ((cQ:ℝ)*scAlpha (k0:ℝ)*(1+(k0:ℝ))) - (gamma:ℝ)*j/2 =
      ((scK0:ℝ) + scKz*z + scKj*j + scKe*e) + (scSb:ℝ)*j + (scS:ℝ)*e +
        (A:ℝ)*min (j+e) (hp:ℝ) := by
    rw [hm1, hm2]
    unfold scAllow
    rw [hpay, hpath, scFee_eq]
    simp only [scK0, scKz, scKj, scKe, scScore]
    push_cast
    ring
  have hΦ : 0 ≤ ((scK0:ℝ) + scKz*z + scKj*j + scKe*e)*(1-z) -
      (scCq:ℝ)*z*((scC1:ℝ)+2*z+j+e) := by
    have hΨ : 0 ≤ (scMa0:ℝ) + scMa1*z - scMa2*z^2 :=
      sc_quad hk0f hz0 hz1 (by exact_mod_cast f17) (by exact_mod_cast f18)
        (by exact_mod_cast f19)
    have hj' : 0 ≤ (scKj:ℝ) + (-((scKj:ℝ)+scCq))*z :=
      sc_lin hk0f hz0 hz1 (by exact_mod_cast f20) (by exact_mod_cast f21)
    have he' : 0 ≤ -(scKe:ℝ) + ((scKe:ℝ)+scCq)*z :=
      sc_lin hk0f hz0 hz1 (by exact_mod_cast f22) (by exact_mod_cast f23)
    have id1 : ((scK0:ℝ) + scKz*z + scKj*j + scKe*e)*(1-z) -
        (scCq:ℝ)*z*((scC1:ℝ)+2*z+j+e) =
        ((scMa0:ℝ) + scMa1*z - scMa2*z^2) + j*((scKj:ℝ) + (-((scKj:ℝ)+scCq))*z) +
        (1-e)*(-(scKe:ℝ) + ((scKe:ℝ)+scCq)*z) := by
      simp only [scMa0, scMa1, scMa2]
      push_cast
      ring
    rw [id1]
    have q1 := mul_nonneg hj0 hj'
    have q2 := mul_nonneg (sub_nonneg.2 he1) he'
    linarith
  have hX : 0 ≤ 2+2*z+2*(theta:ℝ)+(j+e) := by linarith
  have step1 : (cQ:ℝ)*scAlpha z*(2+2*z+2*(theta:ℝ)+(j+e)) ≤
      (cQ:ℝ)*((scQ:ℝ)*z/(1-z))*(2+2*z+2*(theta:ℝ)+(j+e)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hcQ) hX
  have step2 : (cQ:ℝ)*((scQ:ℝ)*z/(1-z))*(2+2*z+2*(theta:ℝ)+(j+e)) ≤
      (scK0:ℝ) + scKz*z + scKj*j + scKe*e := by
    have hG : (cQ:ℝ)*((scQ:ℝ)*z/(1-z))*(2+2*z+2*(theta:ℝ)+(j+e)) =
        (scCq:ℝ)*z*((scC1:ℝ)+2*z+j+e)/(1-z) := by
      simp only [scCq, scC1]
      push_cast
      ring
    rw [hG, div_le_iff₀ h1z]
    linarith
  rw [hrhs]
  linarith

/-! ## Two small members at a high site -/

/-- **Two small members at a high site** (§pair:proof), for every rate `z ≥ f_H`, with the
member charge `2c_Qχ E`. The increment coefficient `α'` is any number with `α' ≤ 1` and
`α' ≤ qz/(1-z)` for `z ≤ 1/2`; this covers `α(z)` with either convention at `z = 1`. -/
theorem twoSmall_check' {z E α' : ℝ} (hz0 : (fH:ℝ) ≤ z) (hE0 : 0 ≤ E) (hE1 : E ≤ 2*(y:ℝ))
    (hα1 : α' ≤ 1) (hαq : z ≤ 1/2 → α' ≤ (scQ:ℝ)*z/(1-z)) :
    (cQ:ℝ)*α'*(2+2*z+2*(theta:ℝ)+E) + 2*(cQ:ℝ)*(chi:ℝ)*E ≤ scAllow z E := by
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,
    f24,f25,f26⟩ := sc_high_facts
  have hfh : (fH:ℝ) < 1/2 := by
    have g := sc_lt f1
    push_cast at g
    linarith
  have hht : (1/2:ℝ) < 1-theta := by
    have g := sc_lt f2
    push_cast at g
    linarith
  have hhpos : (0:ℝ) < Column.h := by exact_mod_cast f3
  have hh : (Column.h:ℝ) = 1-(fH:ℝ)-(theta:ℝ) := by exact_mod_cast f4
  have hcQ : (0:ℝ) ≤ cQ := by exact_mod_cast f10
  have hth : (0:ℝ) ≤ theta := by exact_mod_cast f24
  have hfH0 : (0:ℝ) ≤ fH := by exact_mod_cast f23
  have hy : (0:ℝ) ≤ y := by exact_mod_cast f22
  have hw : 0 ≤ scScore z E := by
    have g6 : (0:ℝ) ≤ 1+(Column.u:ℝ)-2*(ds:ℝ) := by exact_mod_cast f6
    have g7 : (0:ℝ) ≤ (ds:ℝ) := by exact_mod_cast f7
    have g5 : (0:ℝ) ≤ (1+(Column.u:ℝ)-2*(ds:ℝ))*(fH:ℝ)-ds-ds*(y:ℝ) := by exact_mod_cast f5
    have p1 := mul_nonneg g6 (sub_nonneg.2 hz0)
    have p2 := mul_nonneg g7 (show (0:ℝ) ≤ 2*(y:ℝ)-E by linarith)
    unfold scScore
    linarith
  have hpay : (Column.P:ℝ)*max (scScore z E) 0 - 24.55*max (-(scScore z E)) 0 =
      (Column.P:ℝ)*scScore z E := by
    rw [max_eq_left hw, max_eq_right (neg_nonpos.2 hw)]
    ring
  have hAmin : 0 ≤ (A:ℝ)*min E (hp:ℝ) :=
    mul_nonneg (by exact_mod_cast f8) (le_min hE0 (by exact_mod_cast f9))
  have hX : 0 ≤ 2+2*z+2*(theta:ℝ)+E := by linarith
  -- the affine part of the allowance after the members' charge, below the jump
  have hbelow : z < 1-(theta:ℝ) → scAllow z E - 2*(cQ:ℝ)*(chi:ℝ)*E =
      (scH0:ℝ) + scHz*z + scHE*E + (A:ℝ)*min E (hp:ℝ) := by
    intro hzt
    have hpath : pathPrice z =
        2 + ((rho:ℝ)+B-z-(B:ℝ)*((1-z-(theta:ℝ))/(Column.h:ℝ)))/(v:ℝ) := by
      have m0 : max 0 (1-z-(theta:ℝ)) = 1-z-theta := max_eq_right (by linarith)
      have m1 : min 1 ((1-z-(theta:ℝ))/(Column.h:ℝ)) = (1-z-(theta:ℝ))/(Column.h:ℝ) := by
        apply min_eq_right
        rw [div_le_one hhpos]
        linarith
      have m2 : ¬ (1-(theta:ℝ) ≤ z) := by
        intro hc
        linarith
      unfold pathPrice
      rw [m0, m1, ite_eq_right m2]
      ring
    unfold scAllow
    rw [hpay, hpath, scFee_eq]
    simp only [scH0, scHz, scHE, scScore]
    push_cast
    ring
  by_cases hhalf : z ≤ 1/2
  · -- below `1/2`: `α(z) ≤ qz/(1-z)` and a concave quadratic after clearing `1-z`
    have h1z : 0 < 1 - z := by linarith
    have hlin := hbelow (by linarith)
    have hΦ : 0 ≤ ((scH0:ℝ) + scHz*z + scHE*E)*(1-z) - (scCq:ℝ)*z*((scC1:ℝ)+2*z+E) := by
      have hΨ : 0 ≤ (scTa0:ℝ) + scTa1*z - scTa2*z^2 :=
        sc_quad hfh hz0 hhalf (by exact_mod_cast f12) (by exact_mod_cast f13)
          (by have g := sc_le f14; push_cast at g; linarith)
      have hE' : 0 ≤ -(scHE:ℝ) + ((scHE:ℝ)+scCq)*z :=
        sc_lin hfh hz0 hhalf (by exact_mod_cast f15)
          (by have g := sc_le f16; push_cast at g; linarith)
      have id1 : ((scH0:ℝ) + scHz*z + scHE*E)*(1-z) - (scCq:ℝ)*z*((scC1:ℝ)+2*z+E) =
          ((scTa0:ℝ) + scTa1*z - scTa2*z^2) +
          (2*(y:ℝ)-E)*(-(scHE:ℝ) + ((scHE:ℝ)+scCq)*z) := by
        simp only [scTa0, scTa1, scTa2]
        push_cast
        ring
      rw [id1]
      have q1 := mul_nonneg (show (0:ℝ) ≤ 2*(y:ℝ)-E by linarith) hE'
      linarith
    have step1 : (cQ:ℝ)*α'*(2+2*z+2*(theta:ℝ)+E) ≤
        (cQ:ℝ)*((scQ:ℝ)*z/(1-z))*(2+2*z+2*(theta:ℝ)+E) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hαq hhalf) hcQ) hX
    have step2 : (cQ:ℝ)*((scQ:ℝ)*z/(1-z))*(2+2*z+2*(theta:ℝ)+E) ≤
        (scH0:ℝ) + scHz*z + scHE*E := by
      have hG : (cQ:ℝ)*((scQ:ℝ)*z/(1-z))*(2+2*z+2*(theta:ℝ)+E) =
          (scCq:ℝ)*z*((scC1:ℝ)+2*z+E)/(1-z) := by
        simp only [scCq, scC1]
        push_cast
        ring
      rw [hG, div_le_iff₀ h1z]
      linarith
    linarith
  · -- above `1/2`: `α(z) ≤ 1`, and the comparison is affine on each side of `1-θ`
    have hhalf' : (1/2:ℝ) < z := lt_of_not_ge hhalf
    have step1 : (cQ:ℝ)*α'*(2+2*z+2*(theta:ℝ)+E) ≤ (cQ:ℝ)*(2+2*z+2*(theta:ℝ)+E) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα1 hcQ) hX
      linarith
    have hE2 : (scHE:ℝ) - cQ ≤ 0 := by exact_mod_cast f18
    have pE := mul_nonneg_of_nonpos_of_nonpos hE2 (show E - 2*(y:ℝ) ≤ 0 by linarith)
    have hc1 : (scC1:ℝ) = 2+2*(theta:ℝ) := by
      simp only [scC1]
      push_cast
      ring
    by_cases hjump : z < 1-(theta:ℝ)
    · have hlin := hbelow hjump
      have hz2 : (0:ℝ) ≤ scHz-2*cQ := by exact_mod_cast f17
      have pz := mul_nonneg hz2 (show (0:ℝ) ≤ z-1/2 by linarith)
      have hcorner : (0:ℝ) ≤ ((scH0:ℝ)-cQ*scC1)+(scHz-2*cQ)*(1/2)+(scHE-cQ)*(2*(y:ℝ)) := by
        have g := sc_le f19
        push_cast at g
        linarith
      rw [hc1] at hcorner
      linarith
    · have hzt : 1-(theta:ℝ) ≤ z := le_of_not_gt hjump
      have hpath : pathPrice z = 2 + ((rho:ℝ)+B-z+((B:ℝ)-(chi:ℝ)*B))/(v:ℝ) := by
        have m0 : max 0 (1-z-(theta:ℝ)) = 0 := max_eq_left (by linarith)
        have m1 : min (1:ℝ) (0/(Column.h:ℝ)) = 0 := by
          rw [zero_div]
          exact min_eq_right zero_le_one
        unfold pathPrice
        rw [m0, m1, ite_eq_left hzt]
        ring
      have hlin : scAllow z E - 2*(cQ:ℝ)*(chi:ℝ)*E =
          (scG0:ℝ) + scGz*z + scHE*E + (A:ℝ)*min E (hp:ℝ) := by
        unfold scAllow
        rw [hpay, hpath, scFee_eq]
        simp only [scG0, scGz, scHE, scScore]
        push_cast
        ring
      have hz2 : (0:ℝ) ≤ scGz-2*cQ := by exact_mod_cast f20
      have pz := mul_nonneg hz2 (show (0:ℝ) ≤ z-(1-(theta:ℝ)) by linarith)
      have hcorner : (0:ℝ) ≤ ((scG0:ℝ)-cQ*scC1)+(scGz-2*cQ)*(1-(theta:ℝ))+(scHE-cQ)*(2*(y:ℝ)) := by
        exact_mod_cast f21
      rw [hc1] at hcorner
      linarith

theorem twoSmall_check {z E : ℝ} (hz0 : (fH:ℝ) ≤ z) (hE0 : 0 ≤ E) (hE1 : E ≤ 2*(y:ℝ)) :
    (cQ:ℝ)*scAlpha z*(2+2*z+2*(theta:ℝ)+E) + 2*(cQ:ℝ)*(chi:ℝ)*E ≤ scAllow z E :=
  twoSmall_check' hz0 hE0 hE1 (min_le_left _ _) (fun _ => min_le_right _ _)

/-- The draft's form of the two-small check, with the exterior price `S_b E`. -/
theorem twoSmall_check_draft {z E : ℝ} (hz0 : (fH:ℝ) ≤ z) (hE0 : 0 ≤ E)
    (hE1 : E ≤ 2*(y:ℝ)) :
    (cQ:ℝ)*scAlpha z*(2+2*z+2*(theta:ℝ)+E) + (scSb:ℝ)*E ≤ scAllow z E := by
  have h := twoSmall_check hz0 hE0 hE1
  have hs : (scSb:ℝ) ≤ 2*(cQ:ℝ)*(chi:ℝ) := by
    exact_mod_cast (by decide +kernel : scSb ≤ 2*cQ*chi)
  have := mul_le_mul_of_nonneg_right hs hE0
  linarith

end Reservations.Grid
