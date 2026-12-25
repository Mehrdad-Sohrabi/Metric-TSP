import Reservations.ManuscriptSelection

/-!
# The table before descending projection, §13

The incidence at a complementary pair is witnessed by an actual
neighboring mark. No reduced list or selection probability occurs
in this statement.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

structure RawCounts (Z : D.Family) (N : J → Totals) : Prop where
  loss : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j → LossCount q (N j).τ
  low : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.ht q.i ≤ D.height (D.mark q.k) → D.LowCountP q (extra D N j)
  unrep : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → ¬D.Represented (D.mark q.k) → extra D N j ≤ 211
  categoryOne : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → D.Represented (D.mark q.k) →
    ¬D.Represented (D.mark q.i) → extra D N j ≤ 176
  high : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → D.Represented (D.mark q.k) →
    D.Represented (D.mark q.i) → 0 < extra D N j →
      (∃ t f, D.mark q.k + D.mark q.i = D.value t f) ∧
      (extra D N j ≤ 70 ∨ (extra D N j ≤ 105 ∧
        (D.height (D.mark q.k) ≠ D.height (D.mark q.i) ∨
          ∃ l, D.mark l = D.value q.k (!q.c) + (D.mark q.k + D.mark q.i))))

end Reservations.Selection.System.SelectiveScan
