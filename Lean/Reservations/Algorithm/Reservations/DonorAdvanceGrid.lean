import Reservations.DonorAdvanceCatalogue
import Reservations.PrimaryLocalLowGrid
import Reservations.TransferStrictOwner

/-! # §13. Joint primary and ordinary panels at the distinguished upper slot

A singleton draw is still chargeable if both endpoints are unprotected
and the opposite, unique endpoint has not paid its triple. The gate
discards the part already included in the primary panel. Each cell has
weight eight, since the two pivots are fixed.
-/
namespace Reservations.Selection.System.Transfer.LowerPanel.Joint
open Finset Parity UpperPanel DonorTickets
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

def gate (x d c h f k : F) (p a w b g : Bool) : Bool :=
  decide (c+f=0) && w &&
  !strictCover x (x+c) d p a && !strictCover c (x+c) h (!p) b &&
  !(decide (x+c=0) && decide (d=0) && p && !a) &&
  !(decide (x+c=0) && pass x d c h f k p a w b g)

def charge (z : Base) (x d : F) (s : Coins) : ℕ :=
  if gate x d (z 0) (z 1) (z 2) (z 3) (s 0) (s 1) (s 2) (s 3) (s 4) then 1 else 0

def first : Witness.Form → PanelState → F
  | .d0101, z => z none
  | .d1111, z => Slot.hf.read (z ∘ some) + z none

def mark : Witness.Form → PanelState → F
  | .d0101, z => Mark.chf.read (z ∘ some)
  | .d1111, z => z none

def grid (r : Witness.Form) (g : Base → F → F → Coins → ℕ) :=
  8 * ∑ z : PanelState, ∑ s : Coins, g (z ∘ some) (first r z) (mark r z) s

theorem charge_count (r : Witness.Form) : grid r charge = 992 := by
  cases r <;> decide +kernel

end Reservations.Selection.System.Transfer.LowerPanel.Joint
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Joint.charge_count
