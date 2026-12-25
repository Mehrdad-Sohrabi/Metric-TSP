import Reservations.PrimaryLocalPath

/-!
# Shape of the support of the represented state-copy flow
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

def Adj (Z : D.Family) (j k : J) := ∃ e, 0 < demand Z j k e

structure PathFacts (Z : D.Family) : Prop where
  symm : ∀ {j k}, Adj Z j k → Adj Z k j
  loopless : ∀ j, ¬ Adj Z j j
  degree_two : ∀ {j a b c}, Adj Z j a → Adj Z j b → Adj Z j c →
    a ≠ b → b ≠ c → a ≠ c → False
  no_triangle : ∀ {a b c}, Adj Z a b → Adj Z b c → Adj Z c a → False
  no_square : ∀ {a b c d}, Adj Z a b → Adj Z b c → Adj Z c d → Adj Z d a →
    a ≠ c → b ≠ d → False
  no_five : ∀ {a b c d e}, Adj Z a b → Adj Z b c → Adj Z c d → Adj Z d e →
    a ≠ c → b ≠ d → c ≠ e → a ≠ e → False

end Reservations.Selection.System.Transfer.FixedShares
