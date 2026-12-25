import Reservations.TransferSourceCases
import Reservations.PaperSourceSame
import Reservations.PaperSourceBelow

/-!
# Which source estimates still need the positive-n calculation?

All rows with unrepresented residual r are discharged. For positive n
the free unrepresented lower donor and the fully funded C panel of an
unrepresented upper donor also require no further estimate.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {w : OwnerPlan Z}

/-- In paper notation the four rows are l < k with L, l = k,
l > k with I, and the B test when l > k without I. -/
structure PositiveSources (w : OwnerPlan Z) : Prop where
  free : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → D.ht q.i < D.height (D.mark q.k) →
    (D.Represented (D.mark q.i) ∨ paired q) → paidBoth w q
  paired : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → D.height (D.mark q.k) < D.ht q.i → Transfer.paired q → paidBoth w q
  upper : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → D.height (D.mark q.k) = D.ht q.i →
    D.Represented (D.mark q.k) → paidBoth w q
  zeroB : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → D.height (D.mark q.k) = D.ht q.i →
    ¬D.Represented (D.mark q.k) → (twice D (row q) ∨ ¬D.Represented (D.mark q.i)) →
    ∀ b C, bSide w q b C

variable (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    {P₀ : J → ℕ} (hn : w.numbers = tableNumbers Z reg hh P₀)
include reg hh hw hfr ha hn

theorem no_row {j : J} (q : D.SinglePair j) (hz : Z j = .single q) (hpc : ¬D.pairedChild j)
    (un : ¬D.Represented (row q)) : paidBoth w q := by
  have top := D.height_top reg (hh.nz q.k)
  obtain ⟨x,y⟩ := targets_eq reg hh q hz hn
  rcases lt_trichotomy (D.ht q.i) (D.height (D.mark q.k)) with lt|eq|gt
  · by_cases yes : D.Represented (D.mark q.k)
    · exact free_marked reg hh hw q hpc hz hn lt un yes
    have le : (w.numbers j).α ≤ 80 ∧ (w.numbers j).β ≤ 56 := by
      rw [x,y]
      norm_num [sourceTarget,un,lt.not_gt,lt,yes,targets]
    exact meanBounds_below_unrep reg hh Z w hw hfr ha q hpc top lt yes le.1 le.2
  · rw [← eq] at top
    have le : (w.numbers j).α ≤ 192 ∧ (w.numbers j).β = 0 := by
      rw [x,y]
      norm_num [sourceTarget,un,eq,targets]
    exact meanBounds_same_slot reg hh Z w hw hfr q hpc top le.1 le.2
  exact no_representation_high reg hh hw hfr ha q hpc hz hn gt un

theorem from_positive (pos : PositiveSources w) : MeanBounds w := by
  have all (j : J) (q : D.SinglePair j) (hz : Z j = .single q) (hpc : ¬D.pairedChild j) :
      paidBoth w q := by
    by_cases r : D.Represented (row q)
    swap
    · exact no_row reg hh hw hfr ha hn q hz hpc r
    rcases lt_trichotomy (D.ht q.i) (D.height (D.mark q.k)) with lt|eq|gt
    · by_cases lower : D.Represented (D.mark q.i) ∨ paired q
      · exact pos.free j q hz hpc r lt lower
      push Not at lower
      exact free_zero reg hh hw q hpc hz hn lt r lower.2 lower.1
    · by_cases rep : D.Represented (D.mark q.k)
      · exact pos.upper j q hz hpc r eq.symm rep
      by_cases live : twice D (row q) ∨ ¬D.Represented (D.mark q.i)
      · exact fun b C => ⟨fully_funded_C reg hh hw hfr q hpc eq.symm rep b C,
          pos.zeroB j q hz hpc r eq.symm rep live b C⟩
      push Not at live
      exact same_one reg hh hw hfr q hpc hz hn eq.symm rep live.1 (fun _ => live.2)
    exact pos.paired j q hz hpc r gt (high_paired q reg hh gt r)
  exact ⟨fun j q hz hpc b C => (all _ q hz hpc b C).1,
    fun j q hz hpc b C => (all _ q hz hpc b C).2⟩
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.no_row
#print axioms Reservations.Selection.System.Transfer.from_positive
