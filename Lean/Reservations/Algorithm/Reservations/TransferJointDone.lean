import Reservations.TransferJointSource
import Reservations.TransferZeroTie

/-!
# Full equal-top donor comparison
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family} {w : OwnerPlan Z}

theorem paid_tie (reg : D.Regular) (hh : D.Distinct)
    (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (ex : TopExclusion D) (pairs : PairFunding w)
    (q : D.SinglePair j) (tie : level D q.k = level D q.i)
    (hpc : ¬D.pairedChild j) (hz : Z j = .single q)
    {P₀ : J → ℕ} (hn : w.numbers = tableNumbers Z reg hh P₀)
    (rep : D.Represented (row q)) (pe : paired q) (high : markedHigher q) :
    paidBoth w q := by
  by_cases both : D.Represented (D.mark q.k) ∧ D.Represented (D.mark q.i)
  swap
  · exact zero_tie reg hh q tie hw hfr ex pairs hpc hz hn rep pe high both
  obtain ⟨g,p,r⟩ := Joint.frame reg hh Z pe tie both.1 both.2
  have small : D.height (D.mark q.k) < D.ht q.i := tie.trans_lt (top_le reg hh q.i)
  obtain ⟨u,v⟩ := targets_eq reg hh q hz hn
  have le : (w.numbers j).takeC ≤ g.quota/16384 ∧ (w.numbers j).takeB ≤ g.quota/16384 := by
    unfold Totals.takeC Totals.takeB
    rw [u,v]
    unfold level at tie
    rw [tie] at small
    by_cases e : g.p.i = g.r.i
    · have part : partners q := ⟨g.p,g.r,e,g.cPartners hh e⟩
      rw [Joint.Frame.quota,show g.pattern = .cz from ite_eq_left e,ite_eq_left rfl]
      norm_num [sourceTarget,rep,small,small.not_gt,both,tie,part,targets]
    have apart : g.pattern ≠ .cz := by
      unfold Joint.Frame.pattern
      rw [ite_eq_right e]
      split_ifs <;> decide
    rw [Joint.Frame.quota,ite_eq_right apart]
    by_cases part : partners q <;> norm_num [sourceTarget,rep,small,small.not_gt,both,tie,part,targets]
  intro b C
  have src := g.source reg hh hw ex pairs tie p r hpc b C
  exact ⟨le.1.trans (src true),le.2.trans (src false)⟩

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.paid_tie
