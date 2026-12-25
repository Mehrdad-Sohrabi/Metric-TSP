import Reservations.Rates

/-!
# Mass envelopes in the four ranges of remaining-child excess
Multiply the unit prices by the excess before interpolation. The resulting
expressions are sums and maxima of affine functions. All their endpoints
and the slope at infinity are verified by kernel reduction on rationals.
The assertion that each graph term is bounded by the corresponding
envelope is a separate part of the graph argument.
-/
namespace Reservations.Envelope
open Column
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

inductive Form where
  | line (a b : Rat)
  | plus (l r : Form)
  | top (l r : Form)

open Form

def eval : Form → Rat → Rat
  | line a b, e => a*e+b
  | plus f g, e => eval f e + eval g e
  | top f g, e => max (eval f e) (eval g e)

def slope : Form → Rat
  | line a _ => a
  | plus f g => slope f + slope g
  | top f g => max (slope f) (slope g)

structure Panel where
  l : Rat
  r : Rat
  form : Form
  cap : Rat

def good (z : Panel) : Bool :=
  decide (0 ≤ z.l ∧ z.l < z.r ∧ z.cap < peak ∧ eval z.form z.l ≤ z.cap*z.l ∧
    eval z.form z.r ≤ z.cap*z.r)

def hinge (c x : Rat) := top (line 0 0) (line c (-c*x))
def common := plus (line (k-ded-omega) 0) (hinge (sig+ded) cT)
def joint0 := joint 0.20 y0

def low (below : Bool) : Form :=
  let rate := k-ded+cStar*chi/2+2*gamma+joint0-omega
  let f := if below then line (rate+gamma*rho/g) 0 else line rate (gamma*rho)
  plus f (top (line (-A) 0) (line 0 (-A*hp)))

def middle (ca cb : Rat) (small lowPole mixed : Bool) : Form :=
  let pole := if lowPole then line (gamma*(mu*0.20+rho/2)) 0
              else line (gamma*(mu+rho/2)) (-gamma*mu*0.0091/2)
  let other := line (R/(2*theta)) (-rho*gamma/2)
  let add := if mixed then (0.0339 : Rat) else 0
  let credit := if small then (phi-0.5)*y0 else 0
  let ext := line (cStar*chi*(phi+add)) (cStar*chi*(2*add-credit))
  let head := line (gamma*(ca+1/2+1/1272)) (gamma*(rho+cb-2/1272)-A*hp)
  plus (plus (plus common (top pole other)) (plus ext head))
    (plus (hinge (cStar*toll) fixed) (plus (hinge 1.25 0.2) (hinge 0.118 0.045)))

def upperTangent (rate m fix c : Rat) : Form :=
  let height := 2+m-rate*(2-m)*(2+(1-phi)*m)/(4+m)
  let der := 1+rate*(1-phi+12*(2*phi-1)/(4+m)^2)+fix
  top (line (c*phi) 0) (line (c*der) (c*(height-der*m)))

def large (m : Rat) : Form :=
  plus common (plus (upperTangent r0 m 0 (cStar*chi))
    (line (gamma*(2-0.05+1/1272)) (R-A*hp+gamma*(-0.009+0.05*0.282-2/1272))))

def terminals (q : Rat) : Form :=
  let a := headMax*(q-f)/(1-q-theta)
  line a (2*a)

def high (l q : Rat) : Form :=
  let r := if l < 1 then rH else rB*CB/CH
  let corr := if l = 1 then (r-rB)*(3-phi)/5 else 0
  let rebate := if l < 1 then top (line 0 (-gamma*0.7115))
      (line (gamma*0.140) (-gamma*0.793))
    else line (gamma*0.653) (-gamma*0.653*2)
  let head := line (gamma*(1.5+1/1272)) (R-A*hp+gamma*(2-2/1272))
  plus common (plus (upperTangent r l corr (cQ*chi))
    (plus (terminals q) (plus head rebate)))

def far (above : Bool) :=
  let status := if above then line (gamma*mu/2) (gamma*rho) else line 0 0
  plus common (plus (terminals fH) (plus status
    (line (cQ*chi+gamma*1.5) (2*cQ*chi+2*gamma+R-A*hp))))

def fine : Rat → List (Rat × Rat) → List Panel
  | _, [] => []
  | l, (r,q) :: tail =>
    let a := 1.5+(1-K/q)*(1/(2*l)-1)
    ⟨l,r,middle a 0 (decide (r ≤ 0.020)) (decide (r ≤ 0.0091)) false,6.502487020⟩ ::
      fine r tail

def panels : List Panel :=
  [⟨0,g,low true,6.365264911⟩, ⟨g,y0,low false,6.365264911⟩] ++ fine y0 headData ++
  [⟨0.093,0.2,middle 0.5 0.5 false false false,6.502487020⟩,
   ⟨0.2,0.24,middle 0.5 0.5 false false true,6.502487020⟩,
   ⟨0.24,y,middle 0.5 0.5 false false true,6.502487020⟩,
   ⟨y,cT,large y,6.556297646⟩, ⟨cT,0.4,large 0.4,6.556297646⟩,
   ⟨0.4,aH,high 0.4 f,6.556297646⟩, ⟨aH,1,high aH k0,6.556297646⟩,
   ⟨1,2,high 1 fH,6.556297646⟩, ⟨2,4,far false,6.556297646⟩]

def contiguous : Rat → List Panel → Bool
  | l, [] => decide (l = 4)
  | l, z :: zs => decide (l = z.l) && contiguous z.r zs

theorem all_panels : panels.length = 87 ∧ contiguous 0 panels = true ∧ panels.all good = true :=
  by decide +kernel

theorem ray : eval (far true) 4 ≤ 6.556297646*4 ∧ slope (far true) ≤ 6.556297646 ∧
    6.556297646 ≤ peak := by decide +kernel

end Reservations.Envelope
