import Reservations.PrimaryLocalHigh
/-!
# Exact low double panel in §13

The coordinates in the residual planes are C,H,F,K. The two active
owners determine the U and p pivots. Counting on these coordinates
leaves four types of dependent or independent choices for a and a′.
-/
namespace Reservations.Selection.System.Transfer.LowerPanel
open Finset Parity LocalBits UpperPanel
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

inductive Slot | hk | hf | hfk | ck | chk deriving DecidableEq
inductive Mark | hk | hf | hfk | ck | chk | cfk | chf | chfk deriving DecidableEq

def Slot.eval {A : Type} [Add A] (t : Slot) (c h f k : A) : A :=
  match t with
  | .hk => h+k
  | .hf => h+f
  | .hfk => h+(f+k)
  | .ck => c+k
  | .chk => (c+h)+k

def Mark.eval {A : Type} [Add A] (t : Mark) (c h f k : A) : A :=
  match t with
  | .hk => h+k
  | .hf => h+f
  | .hfk => h+(f+k)
  | .ck => c+k
  | .chk => (c+h)+k
  | .cfk => c+(f+k)
  | .chf => (c+h)+f
  | .chfk => (c+h)+(f+k)

abbrev Base := Fin 4 → F
def Slot.read (t : Slot) (b : Base) := t.eval (b 0) (b 1) (b 2) (b 3)
def Mark.read (t : Mark) (b : Base) := t.eval (b 0) (b 1) (b 2) (b 3)

def pass (x d c h f k : F) (p a w b g : Bool) : Bool :=
  UpperPanel.accepted true false true (x+c) c h f k d p a w b g && !(p && decide (x+c=0))

def hit (z : Base) (x d : F) (s : Coins) : ℕ :=
  if pass x d (z 0) (z 1) (z 2) (z 3) (s 0) (s 1) (s 2) (s 3) (s 4) then 1 else 0

def aligned (a b : Slot) := 16 * ∑ z : Base, ∑ s : Coins,
    hit z (a.read z) (a.read z + b.read z) s

def one (a : Slot) (opp : Bool) := 8 * ∑ z : PanelState, ∑ s : Coins,
    hit (z ∘ some) (a.read (z ∘ some) + if opp then z none else 0) (z none) s

def marked (m : Mark) := 8 * ∑ z : PanelState, ∑ s : Coins,
    hit (z ∘ some) (z none) (m.read (z ∘ some)) s

def both := 4 * ∑ z : Option (Option (Fin 4)) → F, ∑ s : Coins,
    hit (z ∘ some ∘ some) (z none) (z (some none)) s

theorem aligned_le (a b : Slot) : aligned a b ≤ 1728 := by
  cases a <;> cases b <;> decide +kernel
theorem one_le (a : Slot) (opp : Bool) : one a opp ≤ 1760 ∧ (one a opp = 1760 → a = .hk ∧ opp = false) := by
  cases a <;> cases opp <;> decide +kernel
theorem marked_le (m : Mark) : marked m ≤ 1696 := by cases m <;> decide +kernel
theorem both_eq : both = 1648 := by decide +kernel

#print axioms aligned_le
#print axioms one_le
#print axioms marked_le
#print axioms both_eq
end Reservations.Selection.System.Transfer.LowerPanel
