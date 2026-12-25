import Reservations.ManuscriptRebateMean
import Reservations.ManuscriptChild
import Reservations.ZeroShift
import Reservations.PaperResidual

/-!
# Mean payments for the first comparison in §13

The transfer formulas depend on the plan and the first mask.
The increasing selection pass is used separately to fund them.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 1750000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {p : D.Profile j} {n : Totals}

inductive Reimbursement (p : D.Profile j) (n : Totals) where
  | zero (a : ZeroSources p)
  | single (a : SingleRebate p) (amount : a.numbers = n)
  | child (a : ChildRebate p)
  | plain (hi : 200 ≤ number p.code)

namespace Reimbursement
def shift : Reimbursement p n → Shift J A
  | .zero a => a.shift
  | .single a _ => a.shift
  | .child a => a.shift
  | .plain _ => fun _ _ _ _ _ => 0

theorem limits (v : Reimbursement p n) (reg : D.Regular) (hh : D.Distinct) :
    PanelLimits p v.shift
      (if number p.code = 100 then (5/6)*n.τ/16384 else 0)
      (if number p.code = 100 then (5/6)*(n.τ+n.ρ-443)/16384 else 0) := by
  cases v with
  | zero a =>
    have ht : number p.code ≠ 100 := by rw [a.layout]; decide
    rw [ite_eq_right ht,ite_eq_right ht]
    have l := a.limits reg hh
    exact ⟨l.neg,l.sum,l.low,l.high⟩
  | single a hn =>
    subst n
    rw [ite_eq_left a.layout,ite_eq_left a.layout]
    exact a.limits reg hh
  | child a =>
    have ht : number p.code ≠ 100 := by have := a.layout;omega
    rw [ite_eq_right ht,ite_eq_right ht]
    exact a.limits reg hh
  | plain hi =>
    have ht : number p.code ≠ 100 := by omega
    rw [ite_eq_right ht,ite_eq_right ht]
    have hn : number p.code/100 ≠ 0 := by omega
    have nn : number p.code/100 ≠ 1 := by omega
    have he : (p.rates.charge:ℝ) = 0 ∧ (p.rates.extra:ℝ) = 0 ∧ 0 ≤ (p.rates.debit:ℝ) := by
      norm_num [Profile.rates,Rates.ofLayout,Rates.data,Rates.charge,hn,nn,Signed.E]
      split <;> norm_num
    have h0 (b C pos) : D.statistic j (Reimbursement.plain (p:=p) (n:=n) hi).shift b C pos = 0 :=
      p.stage_const reg hh _ _ _ 0
    constructor
    · intro b
      rw [h0]
      norm_num [holdback,Signed.E,hi.not_gt]
      split <;> norm_num
    · simp [totalShift,h0,he.1]
    · simp [creditShift,h0,he.1,he.2.1]
    · simp [creditShift,h0,he.1,he.2.1,he.2.2]
end Reimbursement

end Reservations.Selection.System
