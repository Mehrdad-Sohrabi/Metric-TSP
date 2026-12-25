import Reservations.PrimaryLocalHigh
/-!
# The upper one-representation count

The lower mark has sixteen possible dependent forms. The two
exceptional values yielding 1856 each force the opposite summand
to be a mark. A fresh extra bit gives 1600.
-/
namespace Reservations.Selection.System.Transfer.OneHigh
open Finset Parity LocalBits UpperPanel
set_option maxHeartbeats 5000000
set_option maxRecDepth 13000

abbrev Bits := Fin 4 → F
abbrev Signs := Fin 4 → Bool

def prior (u j h : F) (w b : Bool) :=
  (decide (j=0) || decide (h=0)) && (decide (u=0) || (decide (j=0) && decide (h=0))) &&
  ((w || decide (j≠0)) == (b || decide (h≠0)))

def pass (u j c h d : F) (p a w b : Bool) :=
  !ownCover (u+c) d p a &&
  ((decide (u+c=0) && !p && !prior u j h w b) ||
    (decide (j=0) && decide (h=0) && ((!p) == (w != b))))

def hit (z : Bits) (d : F) (s : Signs) : ℕ :=
  if pass (z 0) (z 1) (z 2) (z 3) d (s 0) (s 1) (s 2) (s 3) then 1 else 0

def lin (a b c d : F) (z : Bits) := a*z 0 + b*z 1 + c*z 2 + d*z 3

def census (a b c d : F) := 32*∑ z : Bits,∑ s, hit z (lin a b c d z) s
def free := 16*∑ z : Option (Fin 4) → F,∑ s, hit (z ∘ some) (z none) s

theorem checked : ∀ a b c d : F, census a b c d ≤ 1856 ∧
    (1792 < census a b c d → a=1 ∧ c=1 ∧ (b=0 ∧ d=1 ∨ b=1 ∧ d=0)) := by
  decide +kernel

theorem fresh : free = 1600 := by decide +kernel

#print axioms checked
#print axioms fresh
end Reservations.Selection.System.Transfer.OneHigh
