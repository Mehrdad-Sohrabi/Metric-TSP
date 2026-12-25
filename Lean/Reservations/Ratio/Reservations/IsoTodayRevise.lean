import Reservations.IsoTodayPaired
import Reservations.IsoTodayShift
import Reservations.PrimaryLocalOnce
/-!
# §13, booking the full paired single-representation charge

Only an owner whose upper mark is below its own lower slot and whose
residual is represented changes records. The source predicates for
the high and low double cases are preserved.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical TwoFlows
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}

def revise (Z : D.Family) (raw : J → ℕ) (j : J) :=
  match Z j with
  | .single q =>
    if D.height (D.mark q.k) < D.ht q.i ∧ D.Represented (row q)
    then pairedBudget q else raw j
  | _ => raw j

theorem revise_off (raw : J → ℕ) (hz : Z j = .single q)
    (off : ¬(D.height (D.mark q.k) < D.ht q.i ∧ D.Represented (row q))) :
    revise Z raw j = raw j := by simp [revise,hz,off]

theorem revise_on (raw : J → ℕ) (hz : Z j = .single q)
    (hi : D.height (D.mark q.k) < D.ht q.i) (rep : D.Represented (row q)) :
    revise Z raw j = pairedBudget q := by simp [revise,hz,hi,rep]

theorem revise_paired (raw : J → ℕ) (hz : Z j = .single q)
    (hi : D.height (D.mark q.k) < D.ht q.i) (rep : D.Represented (row q)) :
    localCount Z (revise Z raw) j = pairedBudget q := by
  rw [local_single _ q hz,firstCount,ite_eq_left rep,revise_on raw hz hi rep]

theorem budget_bound (q : D.SinglePair j) : pairedBudget q ≤ 1664 := by
  unfold pairedBudget
  split <;> decide

variable (reg : D.Regular) (hh : D.Distinct) {raw : J → ℕ}

include reg hh

theorem paired_charge (raw : J → ℕ) (hz : Z j = .single q) (hp : ¬ D.pairedChild j)
    (hi : D.height (D.mark q.k) < D.ht q.i) (rep : D.Represented (row q)) :
    counted D j (pairedUnion Z q) ≤ localCount Z (revise Z raw) j := by
  rw [revise_paired raw hz hi rep]
  exact paired_count reg hh hz hp hi rep

theorem paired_primary (hz : Z j = .single q) (hp : ¬D.pairedChild j)
    (hi : D.height (D.mark q.k) < D.ht q.i) (rep : D.Represented (row q)) :
    primaryCount Z j ≤ pairedBudget q := by
  apply le_trans _ (paired_count reg hh hz hp hi rep)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 16384)
  apply D.charge_mono
  exact fun _ _ => ind_imp Or.inl

theorem revise_records (p : PrimaryRecords Z raw) : PrimaryRecords Z (revise Z raw) where
  positive j q hz hp rep := by
    by_cases hi : D.height (D.mark q.k) < D.ht q.i
    · rw [revise_on _ hz hi rep]
      exact paired_primary reg hh hz hp hi rep
    rw [revise_off _ hz (fun h => hi h.1)]
    exact p.positive j q hz hp rep
  exceptional j q hz hp tw eq no := by
    rw [revise_off _ hz (fun h => h.1.ne eq)]
    exact p.exceptional j q hz hp tw eq no
  short j q hz hp tw eq yes no sh := by
    rw [revise_off _ hz (fun h => h.1.ne eq)]
    exact p.short j q hz hp tw eq yes no sh
  low j q hz hp tw lt no yes := by
    rw [revise_off _ hz (fun h => lt.asymm h.1)]
    exact p.low j q hz hp tw lt no yes

theorem revise_owners (ad : owners Z raw) : owners Z (revise Z raw) := by
  intro j q hz hp inc
  by_cases on : D.height (D.mark q.k) < D.ht q.i ∧ D.Represented (row q)
  swap
  · rw [revise_off _ hz on]
    exact ad j q hz hp inc
  obtain ⟨hi,rep⟩ := on
  rw [revise_on _ hz hi rep]
  obtain ⟨M,d,e⟩ := high_paired q reg hh hi rep
  have single := Third.single_at reg hh q hi e
  have cap : pairedBudget q ≤ threshold q := by
    rw [threshold,ite_eq_left hi]
    exact budget_bound q
  apply ordinary_pass
  · apply regular_pass q ((one_risk q rep single).trans (by norm_num))
    rw [firstCount,ite_eq_left rep]
    exact one_bound q rep single cap (fun lt _ => (lt.asymm hi).elim)
  rw [firstCount,ite_eq_left rep]
  exact paired_primary reg hh hz hp hi rep

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.revise_records
#print axioms Reservations.Selection.System.Transfer.Isolated.revise_owners
