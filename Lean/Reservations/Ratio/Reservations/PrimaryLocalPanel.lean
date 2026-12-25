import Reservations.PrimaryLocalRecords
/-!
# The high, twice-represented residual panel in §13
The state is (U,C,H,F,K). Here J=C+F and R=U+C. The two high
pivots have already been fixed by activity at the owner and at
the opposite upper slot. The five signs below are those of p,a,u,c,f.
-/
namespace Reservations.Selection.System.Transfer.UpperPanel
open Finset Parity LocalBits
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
abbrev Coins := Fin 5 → Bool

def accepted (cert special cut : Bool) (u c h f k d : F) (p a w b g : Bool) : Bool :=
  let z := u+c
  let active := decide (c+f=0)
  let covered := (decide (z=0) || decide (d=0)) && (p == (a || decide (d≠0)))
  let prior := active && (decide (u=0) || decide (h=0) || decide (k=0)) &&
    (decide (h≠0) || (w == b)) && (decide (k≠0) || (w != g))
  let single := cut && decide (z=0) && !p && !prior
  let triple := active &&
    ((decide (h=0) && ((!p) == (w != b))) || (decide (k=0) && ((!p) == (w == g))))
  let omitted := (cert && p && decide (d=0) && !a) ||
    (special && decide (z≠0) && decide (h=0) && decide (k=0) && (b == g))
  !covered && (single || (triple && !omitted))

def hits (cert special cut : Bool) (x : PanelState) (d : F) (s : Coins) : ℕ :=
  if accepted cert special cut (x none) (x (some 0)) (x (some 1)) (x (some 2)) (x (some 3))
    d (s 0) (s 1) (s 2) (s 3) (s 4) then 1 else 0

def count (cert special cut : Bool) (d : PanelState → F) : ℕ :=
  8 * ∑ x : PanelState, ∑ s : Coins, hits cert special cut x (d x) s


inductive Shape
  | fh
  | cfh
  | ck
  | cfk
  | hk
  | chk
  | fhk
  | cfhk
  | fu
  | hu
  | chu
  | fhu
  | cfhu
  | ku
  | cku
  | fku
  | cfku
  | hku
  | chku
  | fhku
  | cfhku
  deriving DecidableEq
namespace Shape

def form {A : Type} [Add A] (t : Shape) (u c h f k : A) : A :=
  match t with
  | .fh => f+h
  | .cfh => c+f+h
  | .ck => c+k
  | .cfk => c+f+k
  | .hk => h+k
  | .chk => c+h+k
  | .fhk => f+h+k
  | .cfhk => c+f+h+k
  | .fu => f+u
  | .hu => h+u
  | .chu => c+h+u
  | .fhu => f+h+u
  | .cfhu => c+f+h+u
  | .ku => k+u
  | .cku => c+k+u
  | .fku => f+k+u
  | .cfku => c+f+k+u
  | .hku => h+k+u
  | .chku => c+h+k+u
  | .fhku => f+h+k+u
  | .cfhku => c+f+h+k+u

def read (t : Shape) (w : PanelState) : F :=
  t.form (w none) (w (some 0)) (w (some 1)) (w (some 2)) (w (some 3))

def cert : Shape → Bool
  | .cfh | .cfk | .fu | .chu | .fhu | .cku | .fku | .fhku => true
  | _ => false

def raw : Shape → ℕ
  | .cfh | .cfk => 1600
  | .fhku => 1696
  | .chu | .fhu | .cku | .fku => 1888
  | .chku => 1920
  | .fh | .ck | .fu | .hu | .cfhu | .ku | .cfku => 1952
  | .hk | .cfhk => 1984
  | .chk | .fhk | .hku | .cfhku => 2016

theorem check (t : Shape) : count t.cert (t == .fu) true t.read = t.raw := by
  cases t <;> decide +kernel

theorem unowned : count true false false Shape.fu.read = 1120 := by decide +kernel
end Shape

def freeCount : ℕ := 4 * ∑ x : Option (Option (Fin 4)) → F, ∑ s : Coins,
  hits false false true (x ∘ some) (x none) s

theorem free_check : freeCount = 1984 := by decide +kernel

#print axioms Shape.check
#print axioms Shape.unowned
#print axioms free_check
end Reservations.Selection.System.Transfer.UpperPanel
