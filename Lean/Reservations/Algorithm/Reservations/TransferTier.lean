import Reservations.TransferPairCommon
import Reservations.PaperUpperPlain

/-!
# Remaining source comparisons for the marked allocation

Paired rows with a type-zero higher mark satisfy both comparisons.
At equal tops the two type-zero marks may use their mutual payment.
For an unpaired lower donor strictly below the mark top, only type 1
needs a C comparison. At the same slot with unrepresented upper donor
the four exceptional record shapes suffice for every remaining B test.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1650000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j : J} {w : OwnerPlan Z} {a : Tickets D}

/-- Unrestricted lower donors of types 2 and 3 already meet the
C target for every unpaired record. -/
theorem lower_large_C (reg : D.Regular) (hh : D.Distinct)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j) (lt : D.ht q.i < level D q.k)
    (yes : D.Represented (D.mark q.i)) (large : number (Z q.i).code ≠ 100)
    (le : (w.numbers j).α ≤ 128) (b C : Bool) : cSide w q b C := by
  have fr : Nonempty (FreeRead (Z q.i)) ∧ number (Z q.i).code ≠ 0 := by
    cases Z q.i with
    | empty no => exact (no yes).elim
    | single p => exact ⟨⟨freeSingle hh p⟩,code_single_ne p⟩
    | double p => exact ⟨⟨freeDouble hh p⟩,fun h => by have := code_double p;omega⟩
  have h := meanC_free_all reg hh Z w q hpc (Classical.choice fr.1) fr.2
    (D.height_top reg (hh.nz q.k)) lt (fun x s _ _ off => w.floor_nonneg q.i q.b x s off) b C
  rw [lowC,ite_eq_right large] at h
  exact le_trans (show (w.numbers j).takeC ≤ 3/8/32 by
    unfold Totals.takeC;linarith only [le]) h

structure PanelChecks (w : OwnerPlan Z) (P₀ : J → ℕ) : Prop where
  paired : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → Transfer.paired q → markedHigher q →
    (level D q.k < D.ht q.i ∨ D.ht q.i < level D q.k) → paidBoth w q
  freeC : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → D.ht q.i < level D q.k → ¬Transfer.paired q →
    number (Z q.i).code = 100 → ∀ b C, cSide w q b C
  freeB : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → D.ht q.i < level D q.k → ¬Transfer.paired q →
    D.Represented (D.mark q.i) → ∀ b C, bSide w q b C
  upper : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → level D q.k = D.ht q.i →
    D.Represented (D.mark q.k) → paidBoth w q
  exceptional : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    twice D (row q) → level D q.k = D.ht q.i →
    ¬D.Represented (D.mark q.k) → HighRecord Z q (P₀ j)

theorem panel_checks (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    (ht : TicketNeed w a) (hp : ZeroPairs w) (tr : TrianglesNeed w)
    {P₀ : J → ℕ} (hn : w.numbers = tableNumbers Z reg hh P₀)
    (checks : PanelChecks w P₀) : PositiveSources w where
  free j q hz hpc rep lt yes := by
    by_cases pe : paired q
    · by_cases high : D.Represented (D.mark q.k)
      · have lower := (top_le reg hh q.i).trans lt
        exact checks.paired j q hz hpc rep pe (.inl ⟨lower.le,high⟩) (.inr lt)
      exact half_pair reg hh hw hfr q hpc pe (.inl ⟨(top_le reg hh q.i).trans lt,high⟩)
        (lower_targets reg hh q hz hn rep lt pe)
    have yes := yes.resolve_right pe
    intro b C
    refine ⟨?_,checks.freeB j q hz hpc rep lt pe yes b C⟩
    by_cases one : number (Z q.i).code = 100
    · exact checks.freeC j q hz hpc rep lt pe one b C
    exact lower_large_C reg hh q hpc lt yes one
      (unpaired_targets reg hh q hz hn rep lt pe yes).1 b C
  paired j q hz hpc rep lt pe := by
    by_cases high : markedHigher q
    · exact checks.paired j q hz hpc rep pe high (.inl lt)
    exact pair_base reg hh hw hfr ha ht hp q hpc hz hn rep lt pe high
  upper := checks.upper
  zeroB j q hz hpc rep eq no _ b C :=
    (paid_upper_plain reg hh Z w hw tr hfr ha q hpc hz hn eq no rep
      (fun tw => checks.exceptional j q hz hpc tw eq no) b C).2

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.panel_checks
