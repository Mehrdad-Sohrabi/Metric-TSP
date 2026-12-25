import Reservations.TransferNormal
import Reservations.TransferSourceRest
import Reservations.PaperSourceTail
import Reservations.PaperSourceOne

/-!
# The remaining numerical tests on the upper-donor branch

The ordinary B tests for an unrepresented upper donor follow by charging
its active triples. For two representations and an unrepresented lower
mark, the exceptional count 1569 has a higher target.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {w : OwnerPlan Z}
    {N : J → Totals} {u : Allocation Z} {a : Tickets D}

theorem Allocation.triangles (reg : D.Regular) (hh : D.Distinct)
    (pay : u.Budget a N) : TrianglesNeed (u.plan a reg hh pay) := by
  intro k x s h0 triangle
  exact (u.due_limits a k x s).2.antisymm (u.get_full a reg hh ⟨h0,.inr triangle⟩)

structure PositiveChecks (w : OwnerPlan Z) (P₀ : J → ℕ) : Prop where
  free : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → D.ht q.i < D.height (D.mark q.k) →
    (D.Represented (D.mark q.i) ∨ paired q) → paidBoth w q
  paired : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → D.height (D.mark q.k) < D.ht q.i → Transfer.paired q → paidBoth w q
  upper : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → D.height (D.mark q.k) = D.ht q.i →
    D.Represented (D.mark q.k) → paidBoth w q
  exceptional : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    twice D (row q) → D.height (D.mark q.k) = D.ht q.i →
    ¬D.Represented (D.mark q.k) →
    (D.Represented (D.mark q.i) ∨ P₀ j = 1569+447) → ∀ b C, bSide w q b C

theorem positive_checks (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w) (ht : TrianglesNeed w)
    {P₀ : J → ℕ} (hn : w.numbers = tableNumbers Z reg hh P₀)
    (h : PositiveChecks w P₀) : PositiveSources w where
  free := h.free
  paired := h.paired
  upper := h.upper
  zeroB := by
    intro j q hz hp rep eq no need b C
    have top := D.height_top reg (hh.nz q.k)
    rw [eq] at top
    have bet := (targets_eq reg hh q hz hn).2
    by_cases lo : D.Represented (D.mark q.i)
    · exact h.exceptional j q hz hp (need.resolve_right (not_not.mpr lo)) eq no (.inl lo) b C
    by_cases tw : twice D (row q)
    · by_cases exc : P₀ j = 1569+447
      · exact h.exceptional j q hz hp tw eq no (.inr exc) b C
      have bound : (w.numbers j).β ≤ 56 := by
        rw [bet]
        norm_num [sourceTarget,rep,eq,no,tw,lo,exc,targets]
      exact double_plain_B reg hh Z w hw ht hfr ha q hp top no tw lo bound b C
    have bound : (w.numbers j).β ≤ 32 := by
      rw [bet]
      norm_num [sourceTarget,rep,eq,no,tw,lo,targets]
    exact plain_triple_B reg hh Z w hw ht q hp top no rep lo bound b C
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.positive_checks
