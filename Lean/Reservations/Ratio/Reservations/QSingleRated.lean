import Reservations.QSingleTrace
import Reservations.QSinglePays
import Reservations.DonorNextData
namespace Reservations.Selection.System.Transfer.QSingle
open Finset Classical Parity LocalBits OneHigh UpperPanel FixedShares
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} (p : D.SinglePair j)

def Rated (m : PortLaw.Menu (A:=A)) : Prop :=
  ∃ (B : RowPair D (row p)) (n : ℕ),
    ((∃ w : Bits, D.mark B.u = combination (OneLow.basis B) w ∧ n = tariff (w 0) (w 1) (w 2) (w 3)) ∨
      (D.Fresh (adjoin (D.mark B.u) (OneLow.basis B)) ∧ n = 1088)) ∧
    ∀ {i : J} {b : Bool}, row p = D.mark i → (∃ y, D.mark j = D.mark y + D.value i b) →
      Pays (EmptyRow.col p) (m.pick (D.value i b)).side.port n

end Reservations.Selection.System.Transfer.QSingle
