import Reservations.TransferJoint
import Reservations.TransferScheduled

/-!
# All equal-top rows with at least one unrepresented donor

A P incidence at this top has category zero on its opposite side.
Thus the P increases for categories one and five cannot occur.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j M N : J} {d : Bool}
    {w : OwnerPlan Z} {a : Tickets D}
    (reg : D.Regular) (hh : D.Distinct)
    (q : D.SinglePair j) (tie : level D q.k = level D q.i)

include reg hh tie in
theorem opposite_category (n : ℕ) (op : oppositeQ q n) : n = 0 := by
  obtain ⟨l,p,mark,k,c,rep,cat⟩ := op
  have ap := p.pair.symm.trans mark
  rw [k,c,add_comm (D.value p.i p.b)] at ap
  have slot := add_left_cancel ap
  have e : D.mark q.k = D.mark q.i + D.value p.i p.b :=
    (cancel_right slot).symm.trans (add_comm _ _)
  have lt := shared_below reg hh e tie.symm
  rw [← cat,category,ite_eq_left rep]
  have low : D.ht p.i < D.height (D.mark p.k) := by rw [k];exact lt
  rw [ite_eq_left low]

include reg hh tie in
theorem zero_tie (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (ex : TopExclusion D) (pairs : PairFunding w)
    (hpc : ¬D.pairedChild j) (hz : Z j = .single q)
    {P₀ : J → ℕ} (hn : w.numbers = tableNumbers Z reg hh P₀)
    (rep : D.Represented (row q)) (pe : paired q) (high : markedHigher q)
    (zero : ¬ (D.Represented (D.mark q.k) ∧ D.Represented (D.mark q.i))) :
    paidBoth w q := by
  have mk : ¬unmarked D q.k := by
    intro u
    rcases high with ⟨_,h⟩|⟨_,h⟩
    · exact unmarked_no reg hh u h
    exact unmarked_no reg hh (j:=q.i) (by unfold unmarked;rw [← tie];exact u) h
  unfold unmarked at mk
  push Not at mk
  obtain ⟨N,own⟩ := mk
  have top : D.Top (D.ht N) (D.mark q.k) := by rw [own];exact D.height_top reg (hh.nz _)
  have ti : D.Top (D.ht N) (D.mark q.i) := by rw [own,tie];exact D.height_top reg (hh.nz _)
  have lt := D.lower_top ti (D.mark_lower q.i)
  have small : D.height (D.mark q.k) < D.ht q.i := own.symm.trans_lt lt
  have no1 : ¬oppositeQ q 1 := fun h => (by decide : 1 ≠ (0:ℕ)) (opposite_category reg hh q tie 1 h)
  have no5 : ¬oppositeQ q 5 := fun h => (by decide : 5 ≠ (0:ℕ)) (opposite_category reg hh q tie 5 h)
  obtain ⟨u,v⟩ := targets_eq reg hh q hz hn
  have bounds : (w.numbers j).α ≤ 128 ∧ (w.numbers j).β ≤ 96 := by
    rw [u,v]
    norm_num [sourceTarget,rep,small,small.not_gt,zero,no1,no5,targets]
  obtain ⟨M,d,e⟩ := pe
  have pair : D.mark q.k = D.mark q.i + D.value M d :=
    (cancel_right e.symm).symm.trans (add_comm _ _)
  have low := (shared_below reg hh pair tie.symm).trans_eq own.symm
  have one : number (Z q.k).code = 0 ∨ number (Z q.i).code = 0 := by
    by_cases h : D.Represented (D.mark q.k)
    · exact .inr (no_code (fun a => zero ⟨h,a⟩))
    exact .inl (no_code h)
  intro b C
  have bound := mixed_panel reg hh hw hfr ex pairs q hpc e top ti lt low one b C
  constructor
  · exact le_trans (show (w.numbers j).takeC ≤ 3/256 by
      unfold Totals.takeC;linarith only [bounds.1]) (bound true)
  exact le_trans (show (w.numbers j).takeB ≤ 3/256 by
    unfold Totals.takeB;linarith only [bounds.2]) (bound false)
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.zero_tie
