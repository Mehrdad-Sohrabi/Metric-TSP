import Reservations.Tangent

/-!
# Remaining-child charges in real arithmetic

These are the unadjusted path, spoke and head terms in the cancellation
at the sites. All breakpoints and coefficients use the paper's exact
rational values. The allowance at a small head depends on the matching
row of its table. The upper envelopes in Envelopes are checked separately.
-/
noncomputable section
namespace Reservations.Child
open Column Envelope
set_option maxHeartbeats 2700000

def terminalRate (e : ℝ) :=
  if e ≤ (aH:ℝ) then (f:ℝ) else if e ≤ 1 then (k0:ℝ) else (fH:ℝ)
def terminal (q e : ℝ) := (headMax:ℝ)*(q-f)/(1-q-theta)*(2+e)
def base (e : ℝ) := ((k:ℝ)-ded)*e + ((sig:ℝ)+ded)*max 0 (e-cT)
def path (e : ℝ) := base e + (if e ≤ (y:ℝ) then 1.25*max 0 (e-0.2) else 0)
    + terminal (terminalRate e) e
def spoke (e : ℝ) := if e ≤ (y:ℝ) then 0.118*max 0 (e-0.045) else 0
def distribution (e : ℝ) := min 1 (154*e)
def pole (e : ℝ) := if e ≤ 0.0091 then 0.20*e else e-0.0091/2
def choice (e : ℝ) := max ((gamma:ℝ)*((mu:ℝ)*pole e+(rho:ℝ)*e/2))
  ((R:ℝ)/(2*theta)*e-(rho:ℝ)*gamma*distribution e/2)
def joint (e : ℝ) :=
  if e ≤ (y:ℝ) then (rho:ℝ)*gamma*distribution e+choice e
  else if e ≤ 4 then (R:ℝ) else (R:ℝ)+(gamma:ℝ)*((mu:ℝ)*e/2+rho)
def tollTerm (e : ℝ) := if e ≤ (y:ℝ) then (cStar:ℝ)*toll*max 0 (e-fixed) else 0

def localRebate (e : ℝ) := if e ≤ 1 then min 0.7115 (0.793-0.140*e)
  else 0.653*max 0 (2-e)
def loss (coeff e : ℝ) :=
  (if e < 0.093 then (coeff+1/2)*e else if e ≤ (y:ℝ) then 0.5+e
   else if e < 0.4 then 2*e-(0.009+0.05*(e-0.282))
   else 2+1.5*e-localRebate e) - max 0 (2-e)/1272

def localTerm (coeff e : ℝ) :=
  if e ≤ (y0:ℝ) then e*(2+(rho:ℝ)/max (g:ℝ) e)-(rho:ℝ)*distribution e else loss coeff e

def phiSmall (e : ℝ) :=
  (phi:ℝ)*e - (if e ≤ 0.020 then ((phi:ℝ)-0.5)*min e (y0:ℝ) else 0)
def phiBase (r e : ℝ) := max ((phi:ℝ)*e) (curve r e)
def phiHigh (e : ℝ) :=
  if e ≤ 1 then phiBase rH e else if e < 2 then phiBase (variableRate e) e else 2+e

def exterior (e : ℝ) :=
  if e ≤ (y:ℝ) then (cStar:ℝ)*chi*(phiSmall e + if 0.24 < e then 0.0339*(2+e) else 0)
  else if e < 0.4 then (cStar:ℝ)*chi*phiBase r0 e
  else (cQ:ℝ)*chi*phiHigh e

def head (coeff e : ℝ) := joint e + tollTerm e + (gamma:ℝ)*localTerm coeff e + exterior e

def raw (coeff e : ℝ) := path e + head coeff e + spoke e
def net (coeff e : ℝ) := raw coeff e - (A:ℝ)*min e (hp:ℝ) - (omega:ℝ)*e

theorem hinge_value {a : ℚ} (ha : 0 ≤ a) (t : ℚ) (e : ℝ) :
    value (hinge a t) e = (a:ℝ)*max 0 (e-t) := by
  have hp : (0:ℝ) ≤ a := by exact_mod_cast ha
  simp [value,hinge,mul_max_of_nonneg _ _ hp,sub_eq_add_neg,mul_add]

theorem common_value (e : ℝ) : value common e = base e - (omega:ℝ)*e := by
  rw [common,value,hinge_value (by decide +kernel),value,base]
  push_cast
  ring

theorem terminal_value (q : ℚ) (e : ℝ) : value (terminals q) e = terminal q e := by
  unfold terminals terminal
  simp only [value]
  push_cast
  ring

theorem powers :
    0 < (g:ℝ) ∧ (g:ℝ) < y0 ∧ (y0:ℝ) < fixed ∧ (fixed:ℝ) < 0.0091 ∧
    0.24 < (y:ℝ) ∧ (y:ℝ) < cT ∧ (cT:ℝ) < 0.4 ∧ 0.4 < (aH:ℝ) ∧
    (aH:ℝ) < 1 ∧ 0 < (A:ℝ) ∧ (hp:ℝ) < y0 := by
  norm_num [g,y0,fixed,y,cT,aH,hp]
  exact_mod_cast (by decide +kernel : (0:ℚ) < A)

end Reservations.Child
