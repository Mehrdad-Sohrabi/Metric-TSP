import Reservations.Constants

/-!
# Endpoints for the eight rates, Section 14
This evaluates the stated finite list, including one-sided limits, over Rat.
The geometric and analytical arguments reducing to these expressions are separate.
-/
namespace Reservations.Column
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def ds : Rat := rho-u
def zL : Rat := ds/(2+rho+u)
def Lminus : Rat := 2*(zL+zL^3/3+zL^5/5+zL^7/7+zL^9/9+zL^11/11)
def A : Rat := (P-3.74)*Lminus/2
def omega : Rat := (1-chi)*(1/v+b/t)/2
def k : Rat := f/(1-2*f)
def cT : Rat := 0.34518809178984
def headMax : Rat := max (zeta/v+k+sig) (R/(2*theta))
def path (e : Rat) := k-ded+(sig+ded)*max 0 (1-cT/e)
def joint (j e : Rat) := max (gamma*(mu*j+rho/2)) (R/(2*theta)-rho*gamma/(2*e))
def tail (e : Rat) := gamma*(e/2-max 0 (2-e)/1272)
def tollCost (e : Rat) := cStar*toll*max 0 (e-fixed) + 1.25*max 0 (e-0.2)
def extra (e : Rat) := 0.118*max 0 (1-0.045/e)-A*hp/e
def rate0 (e : Rat) :=
  k-ded+cStar*chi/2+gamma*(2+rho/max g e)+joint 0.20 y0-omega-A*hp/e

def rate1 (e c : Rat) (small low mixed : Bool) :=
  let nu := if low then (0.20 : Rat) else 1-0.0091/(2*e)
  let ext := cStar*chi*(phi*e-(if small then (phi-0.5)*y0 else 0) +
                         (if mixed then 0.0339*(2+e) else 0))
  path e + joint nu e - omega + (ext + tollCost e + gamma*(rho+c) + tail e)/e

def check1 (e c : Rat) (small low mixed : Bool) : Bool :=
  let raw := rate1 e c small low mixed
  let q := extra (if e ≤ 0.093 then 0.093 else y)
  decide (extra e ≤ q ∧ raw + q < 6.502487020)

/-- Verify both ends and the one interior knot where the toll begins. -/
def checkHead (l r price : Rat) : Bool :=
  let slope := 1.5 + (1-K/price)*(1/(2*l)-1)
  let test := fun e => check1 e (slope*e) (decide (r ≤ 0.020)) (decide (r ≤ 0.0091)) false
  decide (y0 ≤ l ∧ l < r ∧ r ≤ 0.093 ∧ K ≤ price) &&
  test l && test r && (if l < fixed ∧ fixed < r then test fixed else true)

def headData : List (Rat × Rat) := [
  (0.0091, 3.410407),
  (0.0092, 3.411301),
  (0.0094, 3.413089),
  (0.0095, 3.413983),
  (0.0096, 3.414878),
  (0.0098, 3.416670),
  (0.010, 3.418462),
  (0.011, 3.427449),
  (0.012, 3.436475),
  (0.013, 3.445540),
  (0.014, 3.454644),
  (0.015, 3.463788),
  (0.016, 3.472971),
  (0.017, 3.482194),
  (0.018, 3.491457),
  (0.019, 3.500761),
  (0.020, 3.510105),
  (0.021, 3.519491),
  (0.022, 3.528917),
  (0.023, 3.538384),
  (0.024, 3.547894),
  (0.026, 3.567038),
  (0.028, 3.586351),
  (0.030, 3.605835),
  (0.032, 3.625493),
  (0.034, 3.645325),
  (0.036, 3.665335),
  (0.038, 3.685525),
  (0.040, 3.705896),
  (0.0405, 3.711017),
  (0.0410, 3.716150),
  (0.0415, 3.721294),
  (0.042, 3.726450),
  (0.0425, 3.731618),
  (0.0430, 3.736797),
  (0.0435, 3.741988),
  (0.044, 3.747191),
  (0.0445, 3.752405),
  (0.0450, 3.757631),
  (0.0455, 3.762869),
  (0.046, 3.768119),
  (0.0465, 3.773381),
  (0.0470, 3.778655),
  (0.0475, 3.783940),
  (0.048, 3.789238),
  (0.0485, 3.794548),
  (0.0490, 3.799869),
  (0.0495, 3.805203),
  (0.050, 3.810552),
  (0.0505, 3.815915),
  (0.0510, 3.821291),
  (0.0515, 3.826678),
  (0.052, 3.832078),
  (0.0525, 3.837490),
  (0.0530, 3.842915),
  (0.0535, 3.848352),
  (0.054, 3.853801),
  (0.0545, 3.859263),
  (0.0550, 3.864738),
  (0.0555, 3.870225),
  (0.056, 3.875725),
  (0.0565, 3.881237),
  (0.0570, 3.886763),
  (0.0575, 3.892301),
  (0.058, 3.897851),
  (0.060, 3.920183),
  (0.063, 3.954071),
  (0.066, 3.988435),
  (0.069, 4.023285),
  (0.072, 4.058629),
  (0.076, 4.106539),
  (0.080, 4.155366),
  (0.084, 4.205135),
  (0.086, 4.230380),
  (0.088, 4.255870),
  (0.093, 4.320688)]

def testHeads : Rat → List (Rat × Rat) → Bool
| l, [] => decide (l = 0.093)
| l, (r, price) :: rest => checkHead l r price && testHeads r rest

def highOne (l r : Rat) :=
  let test := fun e => check1 e ((1+e)/2) false false (decide (0.20 ≤ l))
  test l && test r

def tangent (rate m e : Rat) (slopeFix : Rat := 0) :=
  let height := 2+m-rate*(2-m)*(2+(1-phi)*m)/(4+m)
  let slope := 1+rate*(1-phi+12*(2*phi-1)/(4+m)^2)+slopeFix
  height + slope*(e-m)

def rate2 (m e : Rat) :=
  let head := gamma*(1.5*e-0.009-0.05*(e-0.282))
  path e - omega + (R+head+tail e+cStar*chi*max (phi*e) (tangent r0 m e)-A*hp)/e

def rate3 (l e q : Rat) (above : Bool := false) :=
  let rate := if l < 1 then rH else rB*CB/CH
  let fix := if l = 1 then (rate-rB)*(3-phi)/5 else 0
  let ext := if l = 4 then 2+e else max (phi*e) (tangent rate l e fix)
  let rebate := if l < 1 then min 0.7115 (0.793-0.140*e) else 0.653*max 0 (2-e)
  let head := gamma*(2+e-rebate)
  let status := R + if above then gamma*(mu*e/2+rho) else 0
  let term := headMax*(q-f)*(2+e)/(1-q-theta)
  path e - omega + (cQ*chi*ext+head+tail e+status+term-A*hp)/e

def Ggap : Rat := max (2*alpha*gamma*rho-1.23*chi*rho) (gamma*rho*(2/y0+1))
def Pint : Rat := chi*(max cQ 2.6+(1+R)/2+share+gamma+extCost*delta/(42*(2-theta)))
                      +rho*(1/h-1)/(2*v)
def Prem : Rat := Br-omega
def Proot : Rat := k+sig+2*(cQ+gamma)+(1-chi)*d
def Pgap : Rat := Ggap-d-omega-A-3.74*ds/2

theorem domainChecks : 0 < hp ∧ hp < 1/154 ∧ 1/154 < 1/alpha ∧ 1/alpha < g ∧
    g < y0 ∧ y0 < fixed ∧ fixed < 0.0091 ∧ 0.24 < y ∧ y < cT ∧ cT < 0.4 ∧
    0.4 < aH ∧ aH < 1 ∧ f < k0 ∧ k0 < fH ∧ 0 < r0 ∧ r0 ≤ rH ∧
    phi > 0.5 ∧ 0 < rB ∧ 0 < CH ∧ CH < CB ∧ 0 < A ∧ Lminus < ds ∧
    R+2*gamma > cT*(sig+ded)+A*hp := by decide +kernel

theorem firstPrice : rate0 g < 6.365264911 ∧ rate0 y0 < 6.365264911 ∧
    6.365264911 < peak := by decide +kernel

theorem secondPrice : headData.length = 76 ∧ testHeads y0 headData = true ∧
    highOne 0.093 0.2 = true ∧ highOne 0.2 0.24 = true ∧ highOne 0.24 y = true ∧
    6.502487020 < peak := by decide +kernel

theorem thirdPrice :
    rate2 y y < 6.556297646 ∧ rate2 y cT < 6.556297646 ∧
    rate2 0.4 cT < 6.556297646 ∧ rate2 0.4 0.4 < 6.556297646 ∧
    peak-rate2 y y > 0.0042 ∧ peak-rate2 y cT > 0.0047 ∧
    peak-rate2 0.4 cT > 0.0053 ∧ peak-rate2 0.4 0.4 > 0.000000199 ∧
    6.556297646 < peak := by decide +kernel

theorem fourthPrice :
    rate3 0.4 0.4 f < 6.556297646 ∧ rate3 0.4 aH f < 6.556297646 ∧
    rate3 aH aH k0 < 6.556297646 ∧ rate3 aH 1 k0 < 6.556297646 ∧
    rate3 1 1 fH < 6.556297646 ∧ rate3 1 2 fH < 6.556297646 ∧
    rate3 4 4 fH < 6.556297646 ∧ rate3 4 4 fH true < 6.556297646 ∧
    6.556297646 < peak := by decide +kernel

theorem otherPrices :
    Prem < 6.556297646 ∧ Pint < 6.043888419 ∧ Proot < 5.421228250 ∧
    Pgap < 6.556297646 ∧ 6.556297646 < peak ∧ 6.043888419 < peak ∧
    5.421228250 < peak := by decide +kernel

theorem otherPricesPeak : Prem < peak ∧ Pint < peak ∧ Proot < peak ∧ Pgap < peak :=
  by decide +kernel

end Reservations.Column
