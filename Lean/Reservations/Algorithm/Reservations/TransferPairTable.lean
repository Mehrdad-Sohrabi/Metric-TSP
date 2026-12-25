import Reservations.TransferHalf

/-!
# Numerical targets for paired rows

When the lower donor is unrepresented there is no exceptional
opposite incidence Q. A separated pair with a type-zero higher
mark can therefore be settled by the one-half bound.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1300000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j : J} {w : OwnerPlan Z}
    (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    {P₀ : J → ℕ} (hz : Z j = .single q) (hn : w.numbers = tableNumbers Z reg hh P₀)

theorem no_displacement (no : ¬D.Represented (D.mark q.i)) (n : ℕ) : ¬oppositeQ q n := by
  rintro ⟨l,p,mark,k,c,rep,_⟩
  have ap := p.pair.symm.trans mark
  rw [k,c,add_comm (D.value p.i p.b)] at ap
  have slot := add_left_cancel ap
  rw [row,k,slot,← add_assoc,double_zero,zero_add] at rep
  exact no rep

include reg hh hz hn
theorem pair_targets (rep : D.Represented (row q)) (lt : level D q.k < D.ht q.i)
    (no : ¬D.Represented (D.mark q.i)) :
    (w.numbers j).α ≤ 128 ∧ (w.numbers j).β ≤ 96 := by
  obtain ⟨ax,bx⟩ := targets_eq reg hh q hz hn
  unfold level at lt
  rw [ax,bx]
  norm_num [sourceTarget,rep,lt,lt.not_gt,no,no_displacement q no,targets]

theorem half_targets (rep : D.Represented (row q)) (lt : level D q.k < D.ht q.i)
    (sep : separatedZero q) : (w.numbers j).α ≤ 192 := by
  rcases sep with ⟨_,no⟩|⟨_,no⟩
  · rw [(targets_eq reg hh q hz hn).1]
    unfold level at lt
    simp only [sourceTarget,rep,not_true_eq_false,lt,lt.not_gt,no,false_and,
      not_false_eq_true,↓reduceIte]
    split_ifs <;> norm_num [targets]
  exact (pair_targets reg hh q hz hn rep lt no).1.trans (by norm_num)

theorem lower_targets (rep : D.Represented (row q)) (lt : D.ht q.i < level D q.k)
    (pe : paired q) : (w.numbers j).α ≤ 192 := by
  rw [(targets_eq reg hh q hz hn).1]
  unfold level at lt
  norm_num [sourceTarget,rep,lt,pe,targets]

theorem unpaired_targets (rep : D.Represented (row q)) (lt : D.ht q.i < level D q.k)
    (pe : ¬paired q) (yes : D.Represented (D.mark q.i)) :
    (w.numbers j).α ≤ 128 ∧ (w.numbers j).β ≤ 96 := by
  obtain ⟨ax,bx⟩ := targets_eq reg hh q hz hn
  rw [ax,bx]
  unfold level at lt
  simp only [sourceTarget,rep,lt,pe,yes,not_true_eq_false,↓reduceIte]
  split_ifs <;> norm_num [targets]
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.unpaired_targets
