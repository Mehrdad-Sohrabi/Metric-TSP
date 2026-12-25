import Reservations.Rates
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field

/-!
# The path and covering trees, Section 6

Exact scalar conditions, rank estimates and the shared-deficit calculation.
The graphical hypotheses supplying the local ranks, the two tree bounds and
the contact charges are separate obligations. All closed checks here use
rational or integer arithmetic and the kernel.
-/
namespace Reservations.Paths
open Column
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Price
def α : Rat := 0.0766505783826
def η : Rat := 0.45910475287702
def eps : Rat := 0.04774157897981
def Λ : Rat := 0.08453536361718
def z₀ : Rat := 0.25567943307317
def T : Rat := rho/v
def τ : Rat := zeta/v
def L : Rat := f*τ
def w₀ : Rat := k-ded
def wi : Rat := k+sig
def D₀ : Rat := 3*f-1+2*theta
def qE : Rat := cQ-2*τ-B/(h*v)+R
def β : Rat := η/mu
def τ₁ : Rat := 1+α-zeta/mu
def δ : Rat := τ₁-β
def bp : Rat := eps/f
def ν : Rat := (τ+bp)/2
def cap : Rat := L+3*eps-2*Λ*f
def X₀ : Rat := 2*f*(1-Λ/bp)
def lp : Rat := 1.25*ell
def gs : Rat := R/(2*theta)-ν
def hm : Rat := 1-f-theta-(fH-f)/2
def cp : Rat := R-1
def ae : Rat := 1-L-eps-2.004*ell
def cs : Rat := η*rho/v
def U : Rat := 1-f-2*fH
def up : Rat := 1-f-0.2
def qH : Rat := qE+0.35
def qT : Rat := qE+0.4
def h₂ : Rat := (1.350+xiF)*ell/2

theorem parameters : 0 < f ∧ 0 < theta ∧ 0 < v ∧ 0 < h ∧ 0 < R ∧
    0 < rho ∧ 0 < B ∧ 0 < zeta ∧ 0 < α ∧ 0 ≤ ded ∧ 0 < fH ∧ fH < 1 ∧
    τ = 1+T ∧ R = 1+L-eps ∧ 3*zeta-1 = (1+α)*rho ∧
    headMax = max (τ+wi) (R/(2*theta)) := by decide +kernel

theorem incidence : theta ≤ 1/2 ∧ 3*f+y ≤ 1 ∧ D₀ ≤ h ∧ 0 < D₀ ∧
    mu*gamma ≤ R/2 ∧ y ≤ 1/2 ∧ theta ≤ h ∧ fH ≤ 2*f ∧
    2*f ≤ h ∧ B ≤ h ∧ 8*eps ≤ R ∧ eps/f ≤ R/2 := by decide +kernel

theorem blocked : τ ≤ R/(2*theta) ∧ zeta*(5*f+fH+theta) ≤ 1-theta-rho ∧
    (1-1/mu)*B/v ≤ R := by decide +kernel

theorem triangle : 0 ≤ α ∧ α ≤ v*b/t ∧ 0 ≤ η ∧ η ≤ 1/2 ∧
    0 ≤ δ ∧ δ ≤ β ∧ zeta ≤ 0.4 ∧ h ≤ 1/2 ∧
    (1+α+δ)*rho+τ₁*mu*fH/(1-fH) ≤ zeta ∧ (1+α+τ₁)*rho ≤ zeta :=
  by decide +kernel

theorem elimination : R*(1-theta)/theta ≤ cQ ∧ τ+B/(h*v) ≤ cQ ∧
    0 ≤ qE ∧ d = R+(1+(rho+B/mu)/v)/2 := by decide +kernel

theorem pendant : 3*eps ≤ L ∧ 3*bp ≤ 1 ∧ f ≤ z₀ ∧ z₀ ≤ cap ∧ cap ≤ 2*f ∧
    2*f ≤ 1 ∧ 2*Λ ≤ bp ∧ 0 < X₀ ∧ X₀ < 2*f ∧ 4*eps+Λ*(1-X₀) ≤ z₀ ∧
    T*z₀+3*eps ≤ L ∧ bp/2 ≤ w₀ ∧ f < 4*eps ∧ 4*eps < cap ∧
    bp*X₀ = 2*(eps-Λ*f) := by decide +kernel

theorem marks : R*D₀/(2*theta) ≤ lp ∧ 0 < gs ∧ 3*theta ≤ R ∧
    hm+theta*lp/R ≤ 1 := by decide +kernel

def many (j : Rat) := j*(cp+5*hm/6-(1-5*theta/(6*R))*lp)-1-(j-4)*cp
theorem inactive : 2-theta+theta*lp/R ≤ 1+2*h ∧
    (2-theta/R)*lp ≤ 1-theta+2*cp ∧ (3-theta/R)*lp ≤ 1-theta+3*cp ∧
    (4-theta/R)*lp ≤ 1-theta+h+3*cp ∧
    2-theta+theta*lp/R+(k0-f)/2 ≤ 1+h+1-f-theta ∧
    (3-theta/R)*lp ≤ 1-theta+2*cp+(k0-f)/2 ∧
    R*max (aH-3*(1-f-2*theta)) 0/(2*theta) ≤ 1-theta+2*cp ∧
    0 ≤ many 5 ∧ 0 ≤ many 6 := by decide +kernel

def direct (x q : Rat) : Bool :=
  let HF := max ((2-xiF)*x) (0.832*x+cap)
  let d₁ := 1-f-theta-(q-f)/2+1.25*theta/R*max (x-ν*(ell-x)/gs) 0
  decide (0 < 1-q-theta ∧ HF ≤ d₁+headMax*(q-f)*(d₁/(1-q-theta)-1) ∧ HF+y/2 ≤ 1)
theorem direct_endpoints :
    [0,ν*ell/(ν+gs),ell].all (fun x => [f,k0,fH].all (direct x)) = true :=
  by decide +kernel

def two (affected i x : Rat) := 1-2*L-(2+i)*eps-affected*cs-(2-x)*ell
theorem rank_rates : 0 ≤ two 0 0 0.350 ∧ 0 ≤ two 0 1 0.550 ∧ 0 ≤ two 0 4 1.010 ∧
    0 ≤ two 1 0 0.752 ∧ 0 ≤ two 1 1 1.060 ∧ 0 ≤ two 1 4 1.379 :=
  by decide +kernel

theorem ends : 0 ≤ xiF ∧ xiF ≤ 0.014 ∧ 0.131 ≤ qE ∧ 2*eps ≤ ae ∧
    0.152*ell ≤ eps ∧ D₀ ≤ U ∧ 0.038*ell ≤ 0.131*U/4 ∧ bp/2+0.056 ≤ w₀ ∧
    0.065*ell ≤ 0.056*U ∧ 0.038*ell ≤ 0.131*(1-2*f-fH-0.20)/2 ∧
    eps+0.160*ell ≤ ae := by decide +kernel

def w : Rat := k+sigma1
def sur : Rat := qE+1-2*w
theorem parallel : wi ≤ 1 ∧ w ≤ wi ∧ y ≤ cT ∧ cT ≤ 0.4 ∧ f ≤ w₀ ∧
    2*y+4*f+2*lp ≤ 2 ∧ 0 ≤ sur ∧
    4*f+lp+0.60*(sigma1+ded) ≤ w*(4-6*f)+1.5*sur*(1-3*f-0.20) ∧
    1.5*sur+sigma1+ded ≤ 1.25 ∧ 2*cT*(tadd+ded) ≤ (2-4*f)*tadd ∧
    0.8*ded ≤ 2*f*k := by decide +kernel

def wt : Rat := k+tadd
theorem two_strings : wt ≤ 1/2 ∧ wt ≤ wi ∧ T ≤ 1/2 ∧
    3*wt-qE ≤ 1/2+min T 0.25 ∧ 2*wt-qE ≤ 1/2 := by decide +kernel

def endCost (x : Rat) := max 0 (max (3*x-qE) (4*x-2*qE))
def short (m x : Rat) : Bool := decide
  (x ≤ w₀ ∧ 2*f ≤ (m-2)*ae+x*(2-2*m*f) ∧ (m-1)*endCost x ≤ 1)
theorem small_cycles : short 3 0.17697 = true ∧ short 4 0.131 = true ∧
    2*endCost 0.17697+max 0 (2*0.17697-qE) ≤ τ ∧
    2*endCost 0.17697+max 0 (3*0.17697-qE) ≤ τ+T*min 1 ((h-2*f)/theta) ∧
    4*endCost 0.131 ≤ τ := by decide +kernel

def w₃ : Rat := 0.207166
def r₃ : Rat := endCost w₃
def dd : Rat := max 0 (2*w₃-qE)
theorem three_terminals : w₃ ≤ w₀ ∧ r₃ ≤ 0.60 ∧ 2*r₃ ≤ τ ∧ 3*w₃ ≤ 1/2+qE ∧
    dd ≤ 0.4 ∧ dd ≤ 2*T ∧ r₃+dd+0.15 ≤ 1 ∧ 4*f+0.10*ell ≤ ae+w₃*(4-8*f) ∧
    2*f ≤ 2*(1-f)*w₃ := by decide +kernel

def D₁ : Rat := 2-4*f+qE
def B₁ : Rat := (1-f)*(1+qE)-3*f
def D₂ : Rat := 2-5*f+2*qE
def B₂ : Rat := (1-f)*(1+2*qE)-4*f
theorem densities : f/(1-f) ≤ w₀ ∧ 2*f*f/(1-f) ≤ 2*ae/3 ∧ 4/9 ≤ B₁ ∧
    (max 0 (D₁-9*ae/8))^2 ≤ 4*B₁ ∧ (max 0 (D₂-4*ae/3))^2 ≤ 4*B₂ ∧
    2/3*(D₁-3*B₁/2-2/3) ≤ 2*ae/3 := by decide +kernel

theorem two_terminal_exceptions : 2*f+(0.5+xiF)*ell ≤ 0.60*(2-2*fH-0.40) ∧
    2*f+h₂ ≤ 1.2*up ∧ lp/gs ≤ up ∧ h₂ ≤ qH*up ∧ 1+qH ≤ 2*gs ∧
    qH ≤ 1 ∧ (2*xiF+1)*ell ≤ qH*(1-f) ∧
    (1.350+0.014)*ell/2 ≤ qH*up ∧ 2*f+(1.350+0.014)*ell/2 ≤ 1.2*up ∧
    1.028*ell ≤ qH*(1-f) := by decide +kernel

theorem four_counted :
    (1.10+xiF)*ell ≤ qT*(2-2*f-0.40-D₀) ∧ qT ≤ 1 ∧
    2*f+(1.10+xiF)*ell ≤ ae+3*qT*up ∧ 0.992*ell ≤ 2*ae ∧
    2*f+1.20*ell ≤ 2*ae+3*qT*up ∧ 2*f+1.20*ell ≤ 2*ae+4*qT*up ∧
    6*f+1.20*ell ≤ 2*ae+0.60*(4-4*f-0.80) := by decide +kernel

theorem no_isolates : 0.496*ell ≤ ae ∧ 4*f+0.5*ell ≤ ae+0.60*(2-2*f-0.40) ∧
    2*w₃+0.3 ≤ 1 ∧ 6*f+0.5*ell ≤ ae+w₃*(6-10*f)+0.30*(1-3*f-0.20) :=
  by decide +kernel

end Price

namespace Rank
/- Prices in thousandths. The variables are integers to avoid truncated
subtraction when one of the displayed margins is negative. -/
def price (p : ℤ) (affected : Bool) : ℤ :=
  if affected then (if p = 0 then 752 else if p = 1 then 1060 else 1379)
  else (if p = 0 then 350 else if p = 1 then 550 else 1010)

def stops (p q u a : ℤ) : ℤ :=
  (if p = 1 then max 0 (q-2) else if 2 ≤ p then max 0 (4*(q-1)-p) else 0) +
  (if u=0 ∧ a=0 ∧ p=2 ∧ q=2 then 1 else 0)

def gap (u j m a q : ℤ) (affected : Bool) : ℤ :=
  let p := m+u-j
  736*m+678*a+380*j+(1562-price p affected)*(q-1)+152*stops p q u a-2424+832*u

def initial (u j m a : ℤ) (affected : Bool) : ℤ :=
  if affected then max 2 ((8-u-(m+u-j)-a+1)/2) else 2

def checkRow (u j m a low high : ℤ) : Bool :=
  decide (gap u j m a (initial u j m a false) false = low ∧
    gap u j m a (initial u j m a true) true = high)

/-- Both columns of each nonempty cell of the small direct-rank table. -/
theorem entries :
    [checkRow 0 0 0 0 (-1212) 6, checkRow 0 0 0 2 144 552,
     checkRow 0 0 1 1 2 146, checkRow 0 0 2 0 56 326,
     checkRow 1 0 0 0 (-580) (-436), checkRow 1 0 0 1 98 242,
     checkRow 1 0 1 0 0 422, checkRow 1 0 0 2 776 266,
     checkRow 1 0 1 1 678 309, checkRow 1 0 2 0 584 215,
     checkRow 1 1 0 0 0 1218, checkRow 1 1 0 1 678 1086,
     checkRow 1 1 1 0 536 680, checkRow 1 1 0 2 1356 1764,
     checkRow 1 1 1 1 1214 1358, checkRow 1 1 2 0 1116 1538].all id = true :=
  by decide +kernel

theorem next_entries : gap 0 0 0 0 3 false = 0 ∧ gap 1 0 0 0 3 false = 584 ∧
    gap 1 0 0 0 4 true = 218 := by decide +kernel

/-- Subtracting the bill from the price of the two ranks. Removing the
positive part in the deduction makes the result a lower bound. -/
theorem gap_identity (u j m a q L credit : ℤ) :
    832*(m+q+u-j-1)+1154*(m+q-1)-
      (1250*(m+a+2*q-j)-2004*a-(2000-L)*(q-1)-38*(2*q-j-2*a)-credit) =
    736*m+678*a+380*j+(1562-L)*(q-1)+credit-2424+832*u := by ring

theorem stops_monotone (p q r u a : ℤ) (h : q < r) :
    stops p q u a ≤ stops p r u a + 1 := by
  unfold stops
  split_ifs <;> omega

theorem increasing {u j m a q r : ℤ} (h : q < r) (b : Bool) :
    gap u j m a q b + 31 ≤ gap u j m a r b := by
  have rate : 183 ≤ 1562-price (m+u-j) b := by
    unfold price
    split_ifs <;> omega
  have rise := mul_le_mul_of_nonneg_right rate (show 0 ≤ r-q by omega)
  have hst := stops_monotone (m+u-j) q r u a h
  unfold gap
  dsimp only
  linarith

def exceptional (u j m a q : ℤ) (b : Bool) : Prop :=
  m = 0 ∧ a = 0 ∧ j = 0 ∧
    ((u = 0 ∧ q = 2 ∧ b = false ∧ gap u j m a q b = -1212) ∨
     (u = 1 ∧ q = 2 ∧ b = false ∧ gap u j m a q b = -580) ∨
     (u = 1 ∧ q = 3 ∧ b = true ∧ gap u j m a q b = -436))

instance (u j m a q : ℤ) (b : Bool) : Decidable (exceptional u j m a q b) :=
  by unfold exceptional; infer_instance

private theorem initial_cases :
    ∀ u j : Fin 2, ∀ m a : Fin 3, ∀ b : Bool,
    let x := (u.val : ℤ)
    let y := (j.val : ℤ)
    let z := (m.val : ℤ)
    let w := (a.val : ℤ)
    let q := initial x y z w b
    y ≤ x → (x = 0 → (z+w)%2 = 0) →
    0 ≤ gap x y z w (q+1) b ∧
    (gap x y z w q b < 0 → exceptional x y z w q b) := by decide +kernel

/-- Complete classification for all q≥2, including the parity requirement
and the lower bound on terminal count in the affected case. -/
theorem small_failures {u j m a q : ℤ} {b : Bool}
    (h₀ : 0 ≤ u) (hu : u ≤ 1) (hj : 0 ≤ j) (hju : j ≤ u)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hq : 2 ≤ q)
    (par : u = 0 → (m+a)%2 = 0)
    (size : b = true → 8-u ≤ m+u-j+a+2*q)
    (bad : gap u j m a q b < 0) :
    m = 0 ∧ a = 0 ∧ j = 0 ∧
      ((u = 0 ∧ q = 2 ∧ b = false ∧ gap u j m a q b = -1212) ∨
       (u = 1 ∧ q = 2 ∧ b = false ∧ gap u j m a q b = -580) ∨
       (u = 1 ∧ q = 3 ∧ b = true ∧ gap u j m a q b = -436)) := by
  have base : 0 ≤ stops (m+u-j) q u a := by
    unfold stops
    split_ifs <;> omega
  have rate : 183 ≤ 1562-price (m+u-j) b := by
    unfold price
    split_ifs <;> omega
  have hsmall : m+a ≤ 2 := by
    have rise := mul_le_mul_of_nonneg_right rate (show 0 ≤ q-1 by omega)
    unfold gap at bad
    dsimp only at bad
    have large : 0 ≤ m*58 := by omega
    by_contra h
    have hbig : 2424 ≤ 736*m+678*a+183*(q-1)+832*u := by omega
    linarith
  have cases' := initial_cases ⟨u.toNat,by omega⟩ ⟨j.toNat,by omega⟩
    ⟨m.toNat,by omega⟩ ⟨a.toNat,by omega⟩ b
  simp only [Int.toNat_of_nonneg h₀, Int.toNat_of_nonneg hj,
    Int.toNat_of_nonneg hm, Int.toNat_of_nonneg ha] at cases'
  obtain ⟨hi,hbad⟩ := cases' hju par
  have hiq : initial u j m a b ≤ q := by
    unfold initial
    split
    · rename_i hb
      have hs := size hb
      omega
    · exact hq
  have eq : q = initial u j m a b := by
    by_contra ne
    rcases (show initial u j m a b+1 ≤ q by omega).eq_or_lt with eq|lt
    · rw [eq] at hi
      omega
    · have h := increasing (u := u) (j := j) (m := m) (a := a) lt b
      omega
  rw [eq] at bad ⊢
  exact hbad bad

/-- Rank identities and the one image-count inequality imply (R1). -/
theorem two_ranks {c z h n j a rB rS w : ℤ}
    (hB : rB = n-j+c) (hS : rS = n+z-h)
    (hw : w = c+z-h) (hz : 0 ≤ z) (h0 : h ≤ c+z)
    (image : 3*h ≤ n+a+j+2*w) :
    0 ≤ w ∧ w = rB+rS-2*n+j ∧ 2*n-a-j ≤ 3*rS+2*w := by omega

def largeMargin (m a j q w : ℤ) : ℤ :=
  1886*m+1852*w+(if q = 1 then 1940*a+932*j-1864 else 1550*a+737*j+389*q-1863)

/-- Derive the scaled gap directly from the two-rank inequalities. -/
theorem large_bound {m a j q w rB rS : ℤ}
    (hw : w = rB+rS-2*(m+q)+j) (hr : 2*(m+q)-a-j ≤ 3*rS+2*w) :
    largeMargin m a j q w ≤ 3*(832*rB + 1154*rS -
      (1250*(m+a+2*q-j)-2004*a -
        (if q = 1 then 0 else 621*(q-1)+65*(2*q-j-2*a)))) := by
  unfold largeMargin
  split_ifs <;> omega

theorem large_failures {m a j q w h : ℤ}
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hj : 0 ≤ j) (hq : 1 ≤ q) (hw : 0 ≤ w)
    (hh : 1 ≤ h) (count : 3*h ≤ m+q+a+j+2*w) (bad : largeMargin m a j q w < 0) :
    m = 0 ∧ a = 0 ∧
    ((q = 1 ∧ j = 0 ∧ w = 1 ∧ largeMargin m a j q w = -12) ∨
     (q = 4 ∧ j = 0 ∧ w = 0 ∧ largeMargin m a j q w = -307) ∨
     (2 ≤ q ∧ q+j = 3 ∧ w = 0 ∧ h = 1 ∧ 0 ≤ largeMargin m a j q w+3*(1379-1010)*(q-1))) := by
  unfold largeMargin at *
  split_ifs with hq1
  · have mm : m = 0 := by omega
    have aa : a = 0 := by omega
    have ww : w = 1 := by omega
    omega
  · have mm : m = 0 := by omega
    have aa : a = 0 := by omega
    have ww : w = 0 := by omega
    have qq : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases qq with rfl|rfl|rfl <;> omega

/-- Integer rounding of the second rank at four components. -/
theorem four {rB rS : ℤ} (hw : 0 = rB+rS-8) (hr : 8 ≤ 3*rS) :
    0 ≤ 3*(832*rB+1154*rS-(1250*8-(621*3+65*8))) := by omega

end Rank

namespace Triangle

/-- A discounted chord pays for its premium and the deviation of its
connection threshold. The two lower bounds arise from the two cases in
the Kruskal price search. -/
theorem discount {a u h η π T ρ : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1-η) (hu : 0 ≤ u)
    (hη : 0 ≤ η) (hη' : η ≤ 1/2) (hπ : π ≤ a) (hρ : π ≤ ρ)
    (ht : T ≤ (1-η)*a+u) :
    η*(π+|π-min ρ (T/(1-η))|) ≤ a+u/h-T := by
  have hp : 0 < 1-η := by linarith
  have hd : 0 ≤ u/h := div_nonneg hu hh.le
  have split : T = (1-η)*(T/(1-η)) := by field_simp
  rcases le_total π (T/(1-η)) with up|lo
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_min hρ up))]
    have k := mul_le_mul_of_nonneg_left (min_le_right ρ (T/(1-η))) hη
    have k' := mul_le_mul_of_nonneg_right hh' hd
    have eq : h*(u/h) = u := by field_simp
    have hprice : T/(1-η) ≤ a+u/h := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  · rw [min_eq_right (lo.trans hρ), abs_of_nonneg (sub_nonneg.mpr lo)]
    have k := mul_nonneg (show 0 ≤ 1-2*η by linarith) (sub_nonneg.mpr lo)
    linarith

/-- The extra capacity of one end belongs to the soft-edge bill. -/
theorem chord_pair {β δ π₁ π₂ P : ℝ}
    (hd : 0 ≤ δ) (hm : δ ≤ β) (hn : 0 ≤ π₂) :
    (β+δ)*π₁ ≤ (β*π₁+δ*|π₁-P|)+(β*π₂+δ*|π₂-P|) := by
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (π₁-P)) hd
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (π₂-P)) hd
  linarith [mul_le_mul_of_nonneg_right hm hn]

/-- Local recovery in the triangle packing. A is 1+α_T, c is ζ/μ,
τ is the triangle rate and x the capped predecessor premium. -/
theorem local_recovery {w b a x ρ μ f A c β τ ζ E S l r : ℝ}
    (hw : 0 ≤ w) (hwf : w ≤ f) (hf : f < 1)
    (hb : 0 ≤ b) (hb' : b ≤ ρ) (ha : 0 ≤ a) (ha' : a ≤ ρ)
    (hx : 0 ≤ x) (hx' : x ≤ ρ) (hm : μ = 1+ρ)
    (hA : 1 ≤ A) (hc : 0 ≤ c) (hc' : c*μ = ζ)
    (hβ : 0 ≤ β) (hτ : β ≤ τ) (hrel : τ+c = A)
    (cond₁ : (A+τ)*ρ ≤ ζ)
    (cond₂ : (A+(τ-β))*ρ+τ*μ*f/(1-f) ≤ ζ)
    (he : E = (1-w)*b) (hs : S = (1+a)*w+E)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hsum : l+r ≤ S) :
    A*(l*(ρ-x)+r*a) ≤
      (if 0 < l then A else 1)*w*(ρ-x) + ζ*(S-w) +
        τ*r*(a-b) - (τ*ρ-β*b)*E := by
  have hρ := hb.trans hb'
  have hμ : 0 ≤ μ := by linarith
  have hτ₀ := hβ.trans hτ
  have hE : 0 ≤ E := he.symm ▸ mul_nonneg (by linarith) hb
  have hd : E ≤ S-w := by nlinarith [mul_nonneg ha hw]
  have hsw := hE.trans hd
  have hlc : 0 ≤ A*(ρ-x) := mul_nonneg (by linarith) (sub_nonneg.mpr hx')
  have hrc : 0 ≤ c*a+τ*b := add_nonneg (mul_nonneg hc ha) (mul_nonneg hτ₀ hb)
  have large : S*(c*a+τ*b)+(τ*ρ-β*b)*E ≤ ζ*(S-w) := by
    have hbase : c*a*((1+a)*w) ≤ ζ*a*w := by
      rw [← hc']
      have k := mul_le_mul_of_nonneg_left (show 1+a ≤ μ by linarith)
        (mul_nonneg (mul_nonneg hc ha) hw)
      linarith
    have hfrac : w*b ≤ f/(1-f)*E := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1-f), he]
      linarith [mul_le_mul_of_nonneg_right hwf hb]
    have hcross : τ*b*((1+a)*w) ≤ τ*μ*f/(1-f)*E := by
      have k := mul_le_mul_of_nonneg_left (show 1+a ≤ μ by linarith)
        (mul_nonneg (mul_nonneg hτ₀ hb) hw)
      have k' := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hτ₀ hμ)
      rw [show τ*μ*f/(1-f)*E = τ*μ*(f/(1-f)*E) by ring]
      linarith
    have ht : c*a + τ*ρ+(τ-β)*b ≤ (A+(τ-β))*ρ := by
      rw [← hrel]
      linarith [mul_le_mul_of_nonneg_left ha' hc,
        mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hτ)]
    have k := mul_le_mul_of_nonneg_right (add_le_add_left ht (τ*μ*f/(1-f))) hE
    have k' := mul_le_mul_of_nonneg_right cond₂ hE
    rw [hs]
    linarith
  have mid : S*(A*(ρ-x))+(τ*ρ-β*b)*E ≤ A*w*(ρ-x)+ζ*(S-w) := by
    have k₁ := mul_le_mul_of_nonneg_right cond₁ hsw
    have k₂ := mul_le_mul_of_nonneg_left hd (mul_nonneg hτ₀ hρ)
    have k₃ := mul_nonneg (mul_nonneg (show 0 ≤ A by linarith) hx) hsw
    linarith [mul_nonneg (mul_nonneg hβ hb) hE]
  have billed :
      l*(A*(ρ-x))+r*(c*a+τ*b)+(τ*ρ-β*b)*E ≤
      (if 0 < l then A else 1)*w*(ρ-x)+ζ*(S-w) := by
    by_cases h : 0 < l ∧ c*a+τ*b ≤ A*(ρ-x)
    · rw [ite_eq_left h.1]
      linarith [mul_le_mul_of_nonneg_left h.2 hr, mul_le_mul_of_nonneg_right hsum hlc]
    · have t : l*(A*(ρ-x)) ≤ l*(c*a+τ*b) := by
        rcases hl.eq_or_lt with heq|hlt
        · simp [← heq]
        · exact mul_le_mul_of_nonneg_left (le_of_not_ge fun hn => h ⟨hlt,hn⟩) hl
      have nn : 0 ≤ (if 0 < l then A else 1)*w*(ρ-x) :=
        mul_nonneg (mul_nonneg (by split <;> linarith) hw) (sub_nonneg.mpr hx')
      linarith [mul_le_mul_of_nonneg_right hsum hrc]
  linarith [congrArg (fun k => k*(r*a)) hrel]

theorem packing_recovery {score P S W D C ζ A ρ : ℝ}
    (cap : 3*P ≤ S) (rate : ζ ≤ 2/5) (link : 3*ζ-1 = A*ρ)
    (packing : (2*S-P)/5 ≤ score)
    (charged : A*ρ*P ≤ D+ζ*(S-W)+C) :
    ζ*W ≤ score+D+C := by
  linarith [mul_nonneg (sub_nonneg.mpr rate) (sub_nonneg.mpr cap),
    congrArg (fun x => x*P) link]

end Triangle

namespace Accounting

/-- Coverage of a prescribed edge by the weighted premiums, including
the smaller correction in equation (6.2) (`path:prem`). Here u is the mass-weighted
premium on the second price coordinate. -/
theorem prescribed {z q u h P : ℝ} (hz : h ≤ z) (hh : 0 < h)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (avg : z*P ≤ z*q+u) :
    P ≤ z*q+u/h + max (1-z) 0 * min q P := by
  have zp := hh.trans_le hz
  have un : 0 ≤ u/h := div_nonneg hu hh.le
  have sub : P ≤ q+u/h := by
    apply le_of_mul_le_mul_left _ zp
    have hh' : h*(u/h)=u := by field_simp
    linarith [mul_le_mul_of_nonneg_right hz un]
  rcases le_total z 1 with h₁|h₁
  · rw [max_eq_left (sub_nonneg.mpr h₁)]
    rcases le_total q P with h|h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith [mul_le_mul_of_nonneg_left h zp.le]
  · rw [max_eq_right (sub_nonpos.mpr h₁),zero_mul]
    linarith [le_mul_of_one_le_left hq h₁]

/-- Combine the two token counts. The coefficient on outgoing excess
is exactly what is needed to pay at the child formation prices. -/
theorem token {χ b out incoming pairs rem bypass edit extra : ℝ}
    (hχ : 0 ≤ χ) (hχ' : χ ≤ 1) (hb : 0 ≤ bypass)
    (first : b+out ≤ incoming+pairs+rem+edit+bypass)
    (second : b ≤ incoming+pairs+extra+edit) :
    b+χ*out ≤ incoming+pairs+χ*rem+(1-χ)*extra+edit+bypass := by
  linarith [mul_le_mul_of_nonneg_left first hχ,
    mul_le_mul_of_nonneg_left second (sub_nonneg.mpr hχ'),
    mul_le_mul_of_nonneg_right hχ' hb]

/-- The comparison against the path tour before division by v.
'test' is d_* − Q_test. The total 'pay' contains the terms κ+xπ+Bλ.
'base' is ε+(1/h−1)Δ−Z_gap+B Q_O/h. -/
theorem shared {W test f B ζ ρ B' N Ng fixed Yb db Q U HO Dplus Ip XP edit
    token bill blocked Z Ub CsQs bonus score base pay mid v : ℝ}
    (hw : W = test + f*blocked) (hb : B=f*ζ) (hv : v=ζ-ρ)
    (tri : ζ*(test-Dplus-edit)+B*Z ≤ score+bonus+v*mid)
    (count : B*blocked ≤ B*token+B*(N-Ng)+B'*(fixed-2*N)+(B-B')*Ub+B*Z)
    (tour : 0 ≤ base+(ρ+B')*(2*N+Yb)-B'*fixed+CsQs+v*Ip+
      ρ*(db+W+Q+U+HO-Dplus-N)-bonus-score-B*token-v*XP+B*Ng-pay)
    (hs : bill = (ρ+B)*N-pay) :
    v*W ≤ base+ρ*(db+Q+U+HO)+(ρ+B')*Yb+v*(Dplus+Ip-XP+mid)+CsQs+
      ζ*edit+(B-B')*Ub+bill := by
  have eq : v*W = ζ*test + B*blocked-ρ*W := by rw [hw,hb,hv]; ring
  linear_combination tri + count + tour + eq - hs - (Dplus) * hv

/-- The local rank bound and the terminal incidence bound together give
the covering-tree price. The hypotheses are in units after division by v.
'raw' is the first term of the path bound including Z_mid.
The variable 'art' combines the three child terms B_w+p_w−t_w.
The terms 'raw', 'site', 'rank' group quantities with identical signs.
-/
theorem eliminate {F N D W QO QC QX U HO HT Dplus rank XF XP Ip raw
    CsQs edit Ub site jump marks Va extra E S₀ r comp art M ordinary
    db Yb R T bp BH rq rh cQ wi TH d qE : ℝ}
    (weights : 0 ≤ QO ∧ QC ≤ QO ∧ 0 ≤ QX ∧ 0 ≤ db ∧ 0 ≤ HO ∧ 0 ≤ HT)
    (coef : 0 ≤ bp ∧ 1+T+BH ≤ cQ ∧ rq ≤ cQ ∧ 1+T+wi ≤ TH ∧ rh ≤ TH)
    (he : qE = cQ-2*(1+T)-BH+R) (hd : d=R+(1+T+bp)/2) (hy : Yb=D/2-db)
    (tree : F ≤ 2*N+D/2+W+(QO+QC)+U+HO-Dplus+rank-XF)
    (path : W ≤ raw+BH*QO+T*(db+QO+QC+U+HO)+(T+bp)*Yb+
      Dplus+Ip-XP+CsQs+edit+Ub+site)
    (localPrice : rank+(1+T)*U+Ip+R*marks+CsQs ≤
      R*r+qE*QC+Va+extra+XF+XP+E+wi*(HO+2*S₀))
    (incidence : R*(r+QC+comp+art)+Va+ordinary ≤
      R*(D+M/2)+rq*QX+R*marks+rh*HT)
    (fees : edit+Ub ≤ ordinary+jump) :
    F ≤ raw+d*D-R*(comp+art)+cQ*(QO+QX)+R*M/2+2*wi*S₀+
      (2*N+site+jump)+E+TH*(HO+HT)+extra := by
  obtain ⟨_,hc,hx,hb,ho,ht⟩ := weights
  obtain ⟨hn,hc',hx',ho',ht'⟩ := coef
  have q := mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hc)
  have x := mul_le_mul_of_nonneg_right hx' hx
  have o := mul_le_mul_of_nonneg_right ho' ho
  have g := mul_le_mul_of_nonneg_right ht' ht
  have z := mul_nonneg hn hb
  rw [he] at localPrice
  rw [hd]
  rw [hy] at path
  linear_combination tree + path + localPrice + incidence + fees + q + x + o + g + z

end Accounting

namespace Marginals
open Finset
/-- The extension interval for one new edge. Odd path sums give lower
bounds, even path sums give upper bounds. A backtrack from any odd path
along any even one is the only cross-condition needed. -/
theorem extend (odd even : Finset ℝ)
    (ho : ∀ x ∈ odd, 0 ≤ x) (he : ∀ x ∈ even, 0 ≤ x)
    (walk : ∀ x ∈ odd, ∀ y ∈ even, 1 ≤ x+y) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ (∀ x ∈ odd, 1-x ≤ d) ∧ ∀ y ∈ even, d ≤ y := by
  classical
  let s := insert (0:ℝ) (odd.image fun x => 1-x)
  have ne : s.Nonempty := ⟨0, mem_insert_self _ _⟩
  have ub (u : ℝ) (hn : 0 ≤ u) (ht : ∀ x ∈ odd, 1-x ≤ u) : s.max' ne ≤ u := by
    have h := max'_mem s ne
    rcases mem_insert.mp h with h|h
    · exact h.trans_le hn
    · obtain ⟨x,hx,ex⟩ := mem_image.mp h
      exact ex.symm.trans_le (ht x hx)
  exact ⟨s.max' ne, le_max' s 0 (mem_insert_self _ _),
    ub 1 zero_le_one (fun x hx => sub_le_self _ (ho x hx)),
    fun x hx => le_max' s _ (mem_insert_of_mem (mem_image_of_mem _ hx)),
    fun y hy => ub y (he y hy) (fun x hx => by linarith [walk x hx y hy])⟩

/-- Triangle constraints for three edges, including the perimeter bound. -/
def Compatible (x y z : ℝ) : Prop :=
  x ≤ y+z ∧ y ≤ x+z ∧ z ≤ x+y ∧ x+y+z ≤ 2

/-- Construct all eight atoms of the local three-bit distribution.
Its singles are x,y,z and its disagreement marginals are a,b,c. -/
theorem local_table {x y z a b c : ℝ}
    (h₁ : Compatible x y a) (h₂ : Compatible x z b)
    (h₃ : Compatible y z c) (h₄ : Compatible a b c) :
    ∃ p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : ℝ,
      0 ≤ p₀ ∧ 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ p₃ ∧
      0 ≤ p₄ ∧ 0 ≤ p₅ ∧ 0 ≤ p₆ ∧ 0 ≤ p₇ ∧
      p₀+p₁+p₂+p₃+p₄+p₅+p₆+p₇ = 1 ∧
      p₁+p₃+p₅+p₇ = x ∧ p₂+p₃+p₆+p₇ = y ∧ p₄+p₅+p₆+p₇ = z ∧
      p₁+p₂+p₅+p₆ = a ∧ p₁+p₃+p₄+p₆ = b ∧ p₂+p₃+p₄+p₅ = c := by
  obtain ⟨u₁,u₂,u₃,u₄⟩ := h₁
  obtain ⟨v₁,v₂,v₃,v₄⟩ := h₂
  obtain ⟨w₁,w₂,w₃,w₄⟩ := h₃
  obtain ⟨t₁,t₂,t₃,t₄⟩ := h₄
  let A := (x+y-a)/2
  let B := (x+z-b)/2
  let C := (y+z-c)/2
  let D := 1-x-y-z+A+B+C
  let r := max (max 0 (A+B-x)) (max (A+C-y) (B+C-z))
  have h : r ≤ min (min A B) (min C D) := by
    simp only [r, max_le_iff, le_min_iff, D,A,B,C]
    repeat' apply And.intro
    all_goals linarith
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ :=
    (show (r ≤ A ∧ r ≤ B) ∧ r ≤ C ∧ r ≤ D by simpa only [le_min_iff] using h)
  have h' : (0 ≤ r ∧ A+B-x ≤ r) ∧ A+C-y ≤ r ∧ B+C-z ≤ r := by
    exact ⟨⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨⟨h0,hx⟩,hy,hz⟩ := h'
  refine ⟨D-r,x-A-B+r,y-A-C+r,A-r,z-B-C+r,B-r,C-r,r,
    sub_nonneg.mpr hd,by linarith,by linarith,sub_nonneg.mpr ha,
    by linarith,sub_nonneg.mpr hb,sub_nonneg.mpr hc,h0,?_⟩
  simp only [D,A,B,C]
  repeat' apply And.intro
  all_goals ring

/-- Glue two finite laws agreeing on a separator. Zero-probability
fibres need no arbitrary choice of conditional distributions. -/
theorem glue {I J K : Type*} [Fintype J] [Fintype K]
    (A : I → J → ℝ) (B : I → K → ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i k, 0 ≤ B i k)
    (agree : ∀ i, (∑ j, A i j) = ∑ k, B i k) :
    ∃ C : I → J → K → ℝ, (∀ i j k, 0 ≤ C i j k) ∧
      (∀ i j, ∑ k, C i j k = A i j) ∧ (∀ i k, ∑ j, C i j k = B i k) := by
  let s i := ∑ j, A i j
  have nn (i) : 0 ≤ s i := sum_nonneg fun j _ => ha i j
  refine ⟨fun i j k => A i j*B i k/s i,
    fun i j k => div_nonneg (mul_nonneg (ha i j) (hb i k)) (nn i), ?_, ?_⟩
  · intro i j
    dsimp only
    rw [← Finset.sum_div, ← Finset.mul_sum, ← agree]
    by_cases e : s i = 0
    · have h : A i j ≤ s i := single_le_sum (fun j _ => ha i j) (mem_univ j)
      rw [show A i j = 0 from le_antisymm (h.trans_eq e) (ha i j), zero_mul, zero_div]
    · exact mul_div_cancel_right₀ _ e
  · intro i k
    dsimp only
    rw [← Finset.sum_div, ← Finset.sum_mul, mul_comm]
    by_cases e : s i = 0
    · have h : B i k ≤ ∑ j, B i j := single_le_sum (fun j _ => hb i j) (mem_univ k)
      rw [show B i k = 0 from le_antisymm (h.trans_eq ((agree i).symm.trans e))
        (hb i k), zero_mul, zero_div]
    · exact mul_div_cancel_right₀ _ e

end Marginals

namespace Rank

/-- Shortfall at one heavy component in hundred-millionths, with the
actual coefficient 0.01399977. The bridge exclusion is encoded in the
choice of the second rank. -/
def lossOne (m a j u : ℤ) : ℤ :=
  let second := m + if u = 1 ∧ j = 0 ∧ ¬(a = 2 ∧ m = 0) then 1 else 0
  125000000*(m+a+2-j)-200400000*a-83200000*(m+u-j)-115400023*second

theorem one_failure {m a j u : ℤ}
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hj : 0 ≤ j) (hju : j ≤ u) (hu : u ≤ 1)
    (hsize : 0 < m+u-j+a) (even : u = 0 → (m+a)%2 = 0)
    (isolate : 0 < m → 2 ≤ m+u-j+a) (bad : 0 < lossOne m a j u) :
    (u = 0 ∧ m+a = 2 ∧ lossOne m a j u = 100000000 + 1399977*m-400000*a) ∨
    (u = 1 ∧ j = 1 ∧ m = 0 ∧ a = 1 ∧ lossOne m a j u = 49600000) ∨
    (u = 1 ∧ j = 0 ∧ m = 0 ∧ a = 2 ∧ lossOne m a j u = 16000000) ∨
    (u = 1 ∧ j = 0 ∧ m = 0 ∧ a = 0 ∧ lossOne m a j u = 51399977) := by
  unfold lossOne at *
  dsimp only at bad ⊢
  have hs : m+a ≤ 2 := by split_ifs at bad <;> omega
  have hh : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  have hk : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have huj : (u = 0 ∧ j = 0) ∨ (u = 1 ∧ j = 0) ∨ (u = 1 ∧ j = 1) := by omega
  rcases huj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hh with rfl|rfl|rfl <;> rcases hk with rfl|rfl|rfl <;> split_ifs at bad ⊢ <;> omega

theorem scale : xiF*100000000 = 1399977 ∧ (1.168-xiF)*100000000 = 115400023 :=
  by decide +kernel
end Rank
end Reservations.Paths
