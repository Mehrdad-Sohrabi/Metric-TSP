import Reservations.PrimaryLocalScalar
import Reservations.PrimaryLocalComplete
/-!
# Single representations in the type-one budget table

Only an actual owner of r can create a strict cut. The unowned
case is paid directly. For an owner the input is a preliminary
count bound, and a 640 test only in the low unpaired branch.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.TwoFlows
open Finset Parity LocalBits Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family} (q : D.SinglePair j) {n : ℕ}

def threshold : ℕ :=
  if D.height (D.mark q.k) < D.ht q.i then 1664
  else if D.ht q.i < D.height (D.mark q.k) ∨ D.Represented (D.mark q.k)
    then 1792 else 1856

def OneRecord (Z : D.Family) (q : D.SinglePair j) : Prop :=
  (∃ y, D.mark y = row q) →
    remainingCount Z q ≤ (threshold q : ℝ) ∧
    (D.ht q.i < D.height (D.mark q.k) → ¬paired q →
      1712 < remainingCount Z q → ¬representedPath D j → ZeroData.Limit Z j 640)

theorem one_risk (rep : D.Represented (row q)) (once : ¬twice D (row q)) :
    rho q ≤ 478 := by
  unfold rho debit designation
  simp only [rep,once,↓reduceIte]
  split_ifs <;> norm_num

theorem low_risk (lo : D.ht q.i < D.height (D.mark q.k)) :
    rho q ≤ 417 := by
  simp only [rho,debit,designation,lo,lo.not_gt,↓reduceIte,true_and]
  split_ifs <;> norm_num

theorem one_bound (rep : D.Represented (row q)) (once : ¬twice D (row q))
    (cap : n ≤ threshold q)
    (sm : D.ht q.i < D.height (D.mark q.k) → ¬paired q → n ≤ 1712) :
    768 ≤ allowance q n := by
  have dub : D.height (D.mark q.k) < D.ht q.i → n ≤ 1664 := by
    intro h
    simpa only [threshold,ite_eq_left h] using cap
  rcases lt_trichotomy (D.height (D.mark q.k)) (D.ht q.i) with lt|eq|lt
  · have c : (n:ℝ) ≤ 1664 := by exact_mod_cast dub lt
    simp only [allowance,sourceTarget,debit,rep,lt,lt.not_gt,not_true_eq_false,↓reduceIte]
    split_ifs <;> norm_num [targets] <;> linarith only [c]
  · by_cases hi : D.Represented (D.mark q.k)
    · have c : (n:ℝ) ≤ 1792 := by
        simp [threshold,eq,hi] at cap
        exact_mod_cast cap
      simp only [allowance,sourceTarget,debit,rep,eq,hi,once,lt_self_iff_false,not_true_eq_false,↓reduceIte]
      split_ifs <;> norm_num [targets] <;> linarith only [c]
    have c : (n:ℝ) ≤ 1856 := by
      simp [threshold,eq,hi] at cap
      exact_mod_cast cap
    simp only [allowance,sourceTarget,debit,rep,eq,hi,once,lt_self_iff_false,not_true_eq_false,
      not_false_eq_true,↓reduceIte]
    split_ifs <;> norm_num [targets] <;> linarith only [c]
  by_cases pair : paired q
  · have c : (n:ℝ) ≤ 1792 := by
      simp [threshold,lt,lt.not_gt] at cap
      exact_mod_cast cap
    simp only [allowance,sourceTarget,debit,rep,lt,lt.not_gt,pair,not_true_eq_false,↓reduceIte]
    split_ifs <;> norm_num [targets] <;> linarith only [c]
  have c : (n:ℝ) ≤ 1712 := by exact_mod_cast sm lt pair
  simp only [allowance,sourceTarget,debit,rep,lt,lt.not_gt,pair,once,not_true_eq_false,↓reduceIte]
  split_ifs <;> norm_num [targets] <;> linarith only [c]

theorem one_exception (rep : D.Represented (row q)) (once : ¬twice D (row q))
    (cap : n ≤ threshold q) (lo : D.ht q.i < D.height (D.mark q.k))
    (no : ¬paired q) : 640 ≤ allowance q n := by
  have c : (n:ℝ) ≤ 1792 := by
    simp [threshold,lo,lo.not_gt] at cap
    exact_mod_cast cap
  simp only [allowance,sourceTarget,debit,rep,lo,lo.not_gt,no,once,not_true_eq_false,↓reduceIte]
  split_ifs <;> norm_num [targets] <;> linarith only [c]

theorem one_pass (rep : D.Represented (row q)) (once : ¬twice D (row q))
    (sel : Pick Z q n) (rec' : OneRecord Z q) : singleOK Z q n := by
  have hn := sel.tight (.inl once)
  by_cases owner : ∃ y, D.mark y = row q
  swap
  · have cap : n ≤ 1024 := by
      rw [hn]
      apply Nat.ceil_le.mpr
      rw [remainingCount,ite_eq_right owner,ite_eq_right once]
      norm_num
    apply regular_pass q ((one_risk q rep once).trans (by norm_num))
    rw [firstCount,ite_eq_left rep]
    exact one_bound q rep once (cap.trans (by unfold threshold;split_ifs <;> decide))
      (fun _ _ => cap.trans (by decide))
  obtain ⟨bound,extra⟩ := rec' owner
  have cap : n ≤ threshold q := hn.symm ▸ (Nat.ceil_le.mpr bound)
  by_cases sm : D.ht q.i < D.height (D.mark q.k) → ¬paired q → n ≤ 1712
  · apply regular_pass q ((one_risk q rep once).trans (by norm_num))
    rw [firstCount,ite_eq_left rep]
    exact one_bound q rep once cap sm
  push Not at sm
  obtain ⟨lo,no,h⟩ := sm
  apply smaller_pass q (low_risk q lo) rep (one_exception q rep once cap lo no) (by norm_num)
  apply extra lo no
  by_contra! h'
  have bound : ⌈remainingCount Z q⌉₊ ≤ 1712 := Nat.ceil_le.mpr (by norm_num;exact h')
  omega

#print axioms one_pass
end Reservations.Selection.System.Transfer.TwoFlows
