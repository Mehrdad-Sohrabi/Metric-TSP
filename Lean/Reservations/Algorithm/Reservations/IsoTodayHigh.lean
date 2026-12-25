import Reservations.IsoTodayCensus
import Reservations.PrimaryLocalHigh
/-!
# §13, selecting a single high record for both estimates

The ordinary tally and the bound on the promoted union use the same
panel state. In particular no change to any source predicate or to
the exceptional 2016 record is required.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical UpperPanel
set_option maxHeartbeats 4300000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    (reg : D.Regular) (hh : D.Distinct) (rest : D.ChildRestriction)

def paid (Z : D.Family) (q : D.SinglePair j) (n : ℕ) :=
  ¬D.pairedChild j → twice D (row q) → D.height (D.mark q.k) = D.ht q.i →
    D.Represented (D.mark q.k) → counted D j (promoted q (primary Z j)) ≤ n

include reg hh rest in
theorem paid_high (hz : Z j = .single q) (tw : twice D (row q))
    (hi : D.height (D.mark q.k) = D.ht q.i) :
    ∃ n : ℕ, HighTally Z q n ∧ paid Z q n := by
  by_cases yes : D.Represented (D.mark q.k)
  swap
  · obtain ⟨n,h⟩ := high_counts reg hh rest hz tw hi
    exact ⟨n,h,fun _ _ _ y => (yes y).elim⟩
  obtain ⟨P⟩ := tw.pair
  have lt := panel_below P reg hh hi
  rcases UpperPanel.selected hh P lt with ⟨t,eq⟩|free
  · have own : t = .fu → ∃ y, D.mark y = row q := by
      intro h
      subst t
      exact (UpperPanel.certified P lt hh .fu rfl eq yes).elim
    refine ⟨t.raw,⟨census_known P lt reg hh rest hz t eq own,?_,?_,
      form_record P hh rest t eq own,fun sh h => ⟨P,short_four P reg hh sh eq h⟩⟩,
      fun hp _ _ _ => promoted_known P lt reg hh rest hz hp yes t eq⟩
    all_goals cases t <;> decide
  refine ⟨1984,⟨?_,by decide,by decide,⟨by simp,fun _ _ => ⟨P,.inl free⟩,by simp⟩,
    by simp [ShortRecord]⟩,?_⟩
  · norm_num
    exact census_free P lt reg hh rest hz free
  intro hp _ _ _
  norm_num
  exact promoted_free P lt reg hh rest hz hp free

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.paid_high
