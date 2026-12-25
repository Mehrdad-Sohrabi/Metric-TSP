import Reservations.DonorAdvanceScale

/-! # §13. The lower incidence of a low double opposite a unique high residual

Unlike an upper incidence, this test leaves the shared upper pivot
unconstrained. Sum the two pivot values separately.
-/
namespace Reservations.Selection.System.Transfer.LowerPanel.Joint
open Finset Parity UpperPanel
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

def downGate (u x d c h f k : F) (p a w b g : Bool) : Bool :=
  decide (c = 0) && decide (h = 0) && b &&
  !strictCover x (x+u) d p a && !strictCover u (x+u) f (!p) w &&
  !(decide (x+u = 0) && decide (d = 0) && (p != a) && (p || decide (f ≠ 0))) &&
  !(decide (x+u = 0) && pass x d c h f k p a w b g)

def downCharge (u : F) (z : Base) (x d : F) (s : Coins) : ℕ :=
  if downGate u x d (z 0) (z 1) (z 2) (z 3) (s 0) (s 1) (s 2) (s 3) (s 4) then 1 else 0

def lowerRate : Layout → ℕ
  | .marked .hf | .marked .chf => 1024
  | .one .hf false => 1152
  | .one .hf true => 768
  | _ => 896

theorem lower_count (l : Layout) :
    amount (downCharge 0) l + amount (downCharge 1) l = lowerRate l := by
  cases l with
  | independent => decide +kernel
  | marked m => cases m <;> decide +kernel
  | one a b => cases a <;> cases b <;> decide +kernel

theorem active_lower : ∀ x d f k : F, ∀ p a w g : Bool,
    pass x d 0 0 f k p a w true g = true →
    strictCover x 0 f (!p) w ≠ true → f = 0 ∧ (w = true ↔ p = true) := by
  decide +kernel

end Reservations.Selection.System.Transfer.LowerPanel.Joint
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Joint.lower_count
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Joint.active_lower
