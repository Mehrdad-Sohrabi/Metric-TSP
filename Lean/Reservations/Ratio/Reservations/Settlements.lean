import Reservations.SingleStats
import Reservations.ChildShift
import Reservations.ZeroShift

/-!
# A single family of preliminary adjustments

Type zero and type one use the conditional charging data. Other owners
normally leave the ledger unchanged. A double child of a type-one
parent can use the paired reimbursement rule.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1000000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j : J} {p : D.Profile j}

inductive Settlement (p : D.Profile j) where
  | zero (a : ZeroSources p)
  | single (a : SingleSources p)
  | child (a : ChildSources p)
  | plain (hi : 200 ≤ number p.code) (gain : (p.rates.g:ℝ) ≤ D.gain j)

def Settlement.shift : Settlement p → Shift J A
  | .zero a => a.shift
  | .single a => a.shift
  | .child a => a.shift
  | .plain _ _ => fun _ _ _ _ _ => 0

theorem Settlement.limits (v : Settlement p) (reg : D.Regular) (hh : D.Distinct) :
    ∃ e k, Limits p v.shift e k := by
  cases v with
  | zero a => exact ⟨_,_,a.limits reg hh⟩
  | single a => exact ⟨_,_,a.limits reg hh⟩
  | child a => exact ⟨_,_,a.limits reg hh⟩
  | plain hi hg =>
    have hn : number p.code/100 ≠ 0 := by omega
    have nn : number p.code/100 ≠ 1 := by omega
    have he : (p.rates.charge:ℝ) = 0 ∧ (p.rates.extra:ℝ) = 0 ∧ 0 ≤ (p.rates.debit:ℝ) := by
      norm_num [Profile.rates,Rates.ofLayout,Rates.data,Rates.charge,hn,nn,Signed.E]
      split <;> norm_num
    have h0 (b C pos) : D.statistic j (Settlement.plain hi hg).shift b C pos = 0 :=
      p.stage_const reg hh _ _ _ 0
    refine ⟨0,0,D.zero_allowance hh reg _ _ p.calibrated hg,?_,?_,?_,?_⟩
    · intro b
      rw [h0]
      norm_num [holdback,Signed.E,hi.not_gt]
      split <;> norm_num
    · simp [totalShift,h0,he.1]
    · simp [creditShift,h0,he.1,he.2.1]
    · simp [creditShift,h0,he.1,he.2.1,he.2.2]

abbrev Statements (Z : D.Family) := ∀ j, Settlement (Z j)

def settled (Z : D.Family) (v : Statements Z) (w : J → Bool → ℝ) :=
  revise Z w (fun j => (v j).shift)

theorem shifts_of_settlement (Z : D.Family) (v : Statements Z) (reg : D.Regular)
    (hh : D.Distinct)
    (ok : ∀ w, let g := settled Z v w
       D.Size g ∧ D.FourMixed g ∧ D.FourSlots g ∧ D.FiveSlots g) :
    D.ShiftTarget := ⟨Z,fun j => (v j).shift,fun j => (v j).limits reg hh,ok⟩

end Reservations.Selection.System
#print axioms Reservations.Selection.System.shifts_of_settlement
