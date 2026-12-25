import Reservations.PrimaryLocalShift
/-!
# Single-owner budgets for the zero and double residual cases

The shift test uses 443 + τ − e. In the low unpaired case the
1760 row has the special B increment. On the high double panel
the two possible improvements of the eligible mass are 640 and 720.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.TwoFlows
open Finset Parity LocalBits Classical
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family} (q : D.SinglePair j) {n : ℕ}

def singleOK (Z : D.Family) (q : D.SinglePair j) (n : ℕ) :=
  let L := allowance q (firstCount q n)
  (representedPath D j → rho q ≤ L) ∧
  (¬representedPath D j → 3*rho q ≤ 2*L ∧ (768 ≤ L ∨ ZeroData.Limit Z j L))

theorem regular_pass (h : rho q ≤ 512) (bound : 768 ≤ allowance q (firstCount q n)) :
    singleOK Z q n := by
  dsimp only [singleOK]
  exact ⟨fun _ => by linarith, fun _ => ⟨by linarith,.inl bound⟩⟩

theorem smaller_pass {M : ℝ} (h : rho q ≤ 417) (rep : D.Represented (row q))
    (bound : M ≤ allowance q n) (base : 640 ≤ M)
    (lim : ¬representedPath D j → ZeroData.Limit Z j M) : singleOK Z q n := by
  simp only [singleOK,firstCount,ite_eq_left rep]
  refine ⟨fun _ => by linarith,fun no => ⟨by linarith,.inr ?_⟩⟩
  intro k r adj
  exact (lim no k r adj).trans (by linarith)

theorem no_row_pass (off : ¬D.Represented (row q)) : singleOK Z q n := by
  apply regular_pass q
  · rw [rho,debit,ite_eq_right off]
    linarith only [(designation_range q).1]
  simp only [allowance,firstCount,debit,sourceTarget,off,not_false_eq_true,↓reduceIte]
  by_cases l : D.height (D.mark q.k) < D.ht q.i
  · norm_num [l,targets]
  by_cases g : D.ht q.i < D.height (D.mark q.k)
  · by_cases m : D.Represented (D.mark q.k) <;> norm_num [l,g,m,targets]
  norm_num [l,g,targets]

theorem rho_double (tw : twice D (row q)) (height : D.ht q.i ≤ D.height (D.mark q.k)) :
    rho q ≤ 417 := by
  simp only [rho,debit,designation,tw,tw.repr,height.not_gt,↓reduceIte]
  split_ifs <;> norm_num

theorem low_unpaired (tw : twice D (row q)) (lo : D.ht q.i < D.height (D.mark q.k))
    (no : ¬paired q) (grid : n ≤ 1728 ∨ n = 1760) : singleOK Z q n := by
  apply regular_pass q ((rho_double q tw lo.le).trans (by norm_num))
  simp only [allowance,firstCount,sourceTarget,debit,tw,tw.repr,lo,lo.not_gt,no,not_true_eq_false,
    ↓reduceIte]
  rcases grid with cap|rfl
  · have nf : n ≠ 1502+128+130 := by omega
    have bound : (n:ℝ) ≤ 1728 := by exact_mod_cast cap
    simp only [nf,↓reduceIte]
    split_ifs <;> norm_num [targets] <;> linarith only [bound]
  split_ifs <;> norm_num [targets]; omega

theorem high_ordinary (tw : twice D (row q)) (eq : D.height (D.mark q.k) = D.ht q.i)
    (un : ¬D.Represented (D.mark q.k)) (lower : D.Represented (D.mark q.i))
    (grid : n ≤ 1920 ∨ n = 1952 ∨ n = 1984 ∨ n = 2016) : singleOK Z q n := by
  apply regular_pass q ((rho_double q tw eq.ge).trans (by norm_num))
  simp only [firstCount,allowance,debit,sourceTarget,tw,tw.repr,eq,lt_self_iff_false,un,lower,
    not_true_eq_false,not_false_eq_true,↓reduceIte]
  rcases grid with cap|rfl|rfl|rfl
  · have bound : (n:ℝ) ≤ 1920 := by exact_mod_cast cap
    split_ifs <;> norm_num [targets] <;> linarith only [bound]
  all_goals norm_num [targets]

theorem high_640 (tw : twice D (row q)) (eq : D.height (D.mark q.k) = D.ht q.i)
    (un : ¬D.Represented (D.mark q.k)) (lower : ¬D.Represented (D.mark q.i))
    (cap : n ≤ 2016) : 640 ≤ allowance q n := by
  have bound : (n:ℝ) ≤ 2016 := by exact_mod_cast cap
  simp only [allowance,debit,sourceTarget,tw,tw.repr,eq,lt_self_iff_false,un,lower,
    not_true_eq_false,not_false_eq_true,↓reduceIte]
  split_ifs <;> norm_num [targets] <;> linarith only [bound]

theorem high_720 (tw : twice D (row q)) (eq : D.height (D.mark q.k) = D.ht q.i)
    (yes : D.Represented (D.mark q.k)) (cap : n ≤ 1984 ∨ n = 2016)
    (short : n = 2016 → shortUpper q) : 720 ≤ allowance q n := by
  simp only [allowance,debit,sourceTarget,tw,tw.repr,eq,lt_self_iff_false,yes,
    not_true_eq_false,↓reduceIte]
  rcases cap with cap|rfl
  · have bound : (n:ℝ) ≤ 1984 := by exact_mod_cast cap
    split_ifs <;> norm_num [targets] <;> linarith only [bound]
  simp only [short rfl,↓reduceIte]
  split_ifs <;> norm_num [targets]

#print axioms high_720
#print axioms no_row_pass
end Reservations.Selection.System.Transfer.TwoFlows
