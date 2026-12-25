import Reservations.ManuscriptFunds

/-!
# Slot credit before choosing the amounts of the reimbursements

On a positive slot only the 55 panel or a child C panel can cause a
loss. On a negative slot only a 33 panel can cause a loss. Subtracting
the full possible loss gives a credit determined by the profile and
the unadjusted ledger alone.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {p : D.Profile j} {n : Totals} {x : Mask A} {s : J → Bool}
    {Z : D.Family} {N : J → Totals}

def Profile.rebateCap (p : D.Profile j) (pos : Bool) (x : Mask A) (s : J → Bool) : ℝ :=
  if number p.code = 100 then
    if pos then p.event 55 x s else p.event 33 x s
  else if number p.code / 10 = 31 ∧ pos then p.jointC x s else 0

theorem Profile.rebateCap_nn (p : D.Profile j) (pos : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ p.rebateCap pos x s := by
  unfold rebateCap
  split_ifs
  · exact ind_nonneg _
  · exact ind_nonneg _
  · exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  exact le_rfl

def slotCredit (Z : D.Family) (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  max 0 (6/5 * (rawPayment Z 0 i b x s + 1/6) -
    (Z i).rebateCap (decide (s i = b)) x s)

theorem slotCredit_nn (Z : D.Family) (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ slotCredit Z i b x s := le_max_left _ _

variable [Fintype J]

theorem Reimbursement.inc_floor (a : Reimbursement p n)
    (reg : D.Regular) (hh : D.Distinct) (b C pos : Bool) (x : Mask A) (s : J → Bool) :
    -(5/6)*p.rebateCap pos x s ≤ a.inc b C pos x s := by
  have nn := p.rebateCap_nn pos x s
  cases a with
  | zero q =>
    have hr := (q.range x s).1.trans (q.pointwise reg hh b C x s).1
    cases pos <;> simp only [inc,ZeroSources.shift] <;> linarith only [nn,hr]
  | plain hi =>
    simp only [inc]
    linarith only [nn]
  | single q _ =>
    have hb := (q.rebateB_limits b C x s).2.trans (q.rangeB x s).2
    have hc := (q.rebateC_limits b true x s).2.trans (q.rangeC x s).2
    have h0 := (q.rebateC_limits b false x s).2.trans (q.rangeC x s).2
    have hr := (q.need_range C x s).1.trans (q.raise_limits reg hh b C x s).1
    cases C <;> cases pos <;>
      simp only [inc,SingleRebate.inc,Profile.rebateCap,q.layout,ite_true,Bool.false_eq_true,ite_false] <;>
      linarith only [hb,hc,h0,hr]
  | child q =>
    have ne : number p.code ≠ 100 := by have := q.layout;omega
    cases C <;> cases pos <;>
      simp only [inc,ChildRebate.shift,Profile.rebateCap,ne,q.layout,true_and,
        ite_true,Bool.false_eq_true,ite_false] <;>
      linarith only [q.costRange x s,q.savingRange x s]

theorem slotCredit_le (v : Reimbursements Z N) (reg : D.Regular) (hh : D.Distinct)
    (j : J) (b : Bool) (x : Mask A) (s : J → Bool) (hm : x (D.mark j) = 0) :
    -1/6 + 5/6 * slotCredit Z j b x s ≤ reimbursed v j b x s := by
  have hr : -1/6 ≤ reimbursed v j b x s := ((reimbursement_size v reg hh 0).range j b x s).1
  rw [slotCredit]
  rcases le_total 0 (6/5 * (rawPayment Z 0 j b x s + 1/6) -
      (Z j).rebateCap (decide (s j = b)) x s) with hp|hp
  · rw [max_eq_right hp,reimbursed,active_reimbursed _ _ _ _ _ hm,Reimbursement.cost]
    linarith only [(v j).inc_floor reg hh b (decide (x (D.value j b) = 0)) (decide (s j = b)) x s]
  rw [max_eq_left hp]
  linarith only [hr]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.slotCredit_le
