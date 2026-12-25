import Reservations.PaperRecordShapes

/-!
# Geometry for the 1502 record at a low slot

The residual top U is automatically above the lower mark, so
adjoining this mark to U,C,H,F,K tests its independence from C,H,F,K.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}

def LowRecord (q : D.SinglePair j) (raw : ℕ) : Prop :=
  raw = 1760 → ∃ P : ResidualPair D (row q), D.value q.i q.b = P.form .HK ∧
      D.Fresh (adjoin (D.mark q.i) P.rows)

end Reservations.Selection.System.Transfer
