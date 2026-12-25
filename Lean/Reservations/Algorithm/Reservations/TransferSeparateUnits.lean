import Reservations.TransferSeparateOffer

/-!
# Integer units for the double lower panel

The denominator of the rate is 1024, and the residual after
subtracting the seven-sixteenths estimate is measured in units
of 1/2048. All calculations are exact.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j i k M : J} {q : D.SinglePair j} {a : A}

def dKey (c f h k : F) (v l r : Bool) : ℕ :=
  1000 * digit c (c+f) v + 100 * digit c h l + 10 * digit f (c+f) (!v) + digit f k r

def IsDKey (k : ℕ) := ∃ c f h z v l r, dKey c f h z v l r = k

structure Rows (V : Type) where
  c : V
  f : V
  h : V
  k : V
  w : V
  t : V

inductive Mode where
  | free | left | right
  deriving DecidableEq

def Mode.forced (m : Mode) (l r s : Bool) :=
  match m with
  | .free => s
  | .left => !l
  | .right => !r

def aligned (m : Mode) (y : Rows F) : Bool :=
  match m with
  | .free => true
  | .left => y.w == y.c+y.h && y.t == y.h
  | .right => y.w == y.f+y.k && y.t == y.k

def units (R : ℕ → ℕ) (m : Mode) (y : Rows F) (v l r s : Bool) : ℤ :=
  let b := dKey y.c y.f y.h y.k v l r
  if y.w = 0 then
    if y.t ≠ 0 ∨ m.forced l r s = true then (if doubleCovered b then (R b:ℤ)-1024 else 0)
    else (R b:ℤ)
  else 2*(R b:ℤ)

def charge (R : ℕ → ℕ) (y : Rows F) (v l r s : Bool) :=
  let b := dKey y.c y.f y.h y.k v l r
  Frame.rebate y.w (decide (y.t ≠ 0 ∨ s = true)) ((R b:ℝ)/1024) (doubleCovered b)

theorem charge_units_double (R : ℕ → ℕ) (m : Mode) (y : Rows F) (v l r s : Bool) :
    charge R y v l r (m.forced l r s) = (units R m y v l r s : ℝ) / 2048 := by
  simp only [charge,units,Frame.rebate,decide_eq_true_eq]
  split_ifs <;> push_cast <;> ring

def bothI (f : Bool → ℤ) : ℤ := f true + f false

def sixteen (R : ℕ → ℕ) (m : Mode) (y : Rows F) :=
  bothI fun s => bothI fun r => bothI fun l => bothI fun v => units R m y v l r s

def Rows.bits (X : Rows A) (x : Mask A) : Rows F :=
  ⟨x X.c,x X.f,x X.h,x X.k,x X.w,x X.t⟩

def Frame.rows (g : Frame q) (p : D.Doubled g.L) : Rows A :=
  ⟨D.value p.k p.b,D.value p.l p.c,D.mark p.k,D.mark p.l,g.w,g.T⟩

def Frame.mode (g : Frame q) (p : D.Doubled g.L) : Mode :=
  if g.p.i = p.k then .left else if g.p.i = p.l then .right else .free


end Reservations.Selection.System.Transfer.Separate

#print axioms Reservations.Selection.System.Transfer.Separate.charge_units_double
