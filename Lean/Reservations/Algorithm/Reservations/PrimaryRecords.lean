import Reservations.PaperLowRecord
import Reservations.PaperShortRecord
import Reservations.TransferNormal
import Reservations.PaperRecordShapes

/-!
# Primary counts on represented residual rows (§13)
The upper counts use the denominator 16384. At a double residual
with an unrepresented upper donor the four extreme rows additionally
constrain which mark forms appear in the source calculation.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j : J}

structure PrimaryRecords (Z : D.Family) (P₀ : J → ℕ) : Prop where
  positive : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    D.Represented (row q) → primaryCount Z j ≤ P₀ j
  exceptional : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    twice D (row q) → D.height (D.mark q.k) = D.ht q.i →
    ¬ D.Represented (D.mark q.k) → HighRecord Z q (P₀ j)

  short : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    twice D (row q) → D.height (D.mark q.k) = D.ht q.i →
    D.Represented (D.mark q.k) → ¬ D.Represented (D.mark q.i) →
    shortUpper q → ShortRecord q (P₀ j)

  low : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    twice D (row q) → D.ht q.i < D.height (D.mark q.k) → ¬ paired q →
    D.Represented (D.mark q.i) → LowRecord q (P₀ j)

theorem PrimaryRecords.primary_le {P₀ : J → ℕ} (h : PrimaryRecords Z P₀)
    (reg : D.Regular) (hh : D.Distinct)
    (q : D.SinglePair j) (hz : Z j = .single q) (hp : ¬ D.pairedChild j) :
    primaryCount Z j ≤ localCount Z P₀ j :=
  initial reg hh P₀ q hz hp (h.positive j q hz hp)

end Reservations.Selection.System.Transfer
