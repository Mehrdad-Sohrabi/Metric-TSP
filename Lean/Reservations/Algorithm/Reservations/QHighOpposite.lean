import Reservations.QDoublePaid
/-! # §13. A high Q owner paired to a higher-mark P port -/
noncomputable section
namespace Reservations.Selection.System.Transfer.CompleteIncidence
open Finset Parity Classical FixedShares
set_option maxHeartbeats 3100000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k)
    (hp : Z j = .single p) (hq : Z k = .single q)


variable (eq : q.i = i) (opp : q.b = !b)
include reg hh
include adj hp hq eq opp
theorem high_turn (hit : live Z j k i b x s) (act : x (D.mark p.k) = 0)
    (low : x (D.mark p.i) = 0)
    (sameH : D.height (D.mark p.k) = D.ht p.i) (large : D.height (D.mark p.k) < D.ht i) :
    D.ht p.i < D.ht i ∧ D.height (D.mark q.k) < D.ht q.i ∧
    D.ht p.i < D.ht q.i ∧ row q = D.value q.i (!q.b) + D.value p.i p.b ∧
    Isolated.activeTriple q q.i p.i (!q.b) p.b x s := by
  have mark := owner reg hh adj hq eq opp p hit.2.1.2.2.1
  obtain ⟨same,up⟩ := upper_opposite reg hh adj p q
  have lt := And.intro (sameH.symm.trans_lt large) large
  have lc := lower_positive reg hh adj hp hq eq opp hit act low
  have uc := positive reg hh adj hq eq opp p hit act
  have sign : s q.k ≠ !q.c := by
    have su : s q.k = q.c := by simpa only [same,up,Bool.not_not] using uc.2.2
    rw [su]; cases q.c <;> decide
  have ss : s q.i = !q.b := by rw [eq,opp,Bool.not_not];exact hit.2.1.2.2.2.2.2
  refine ⟨lt.1,by rw [←same,eq];exact lt.2,by rw [eq];exact lt.1,?_,?_⟩
  · have h := EmptyRow.lower_sum reg hh adj.symm q p (cancel_right hit.2.1.2.2.1).symm
    rw [h,eq,opp,Bool.not_not,add_comm]
  refine ⟨by rw [←same];exact act,by rw [eq];exact hit.2.1.2.2.2.1,low,?_⟩
  simp only [evenSigns,sign,ss,lc.2.2,decide_false,decide_true,pop]
  decide


theorem high_opposite_paid (hit : live Z j k i b x s) (act : x (D.mark p.k) = 0)
    (low : x (D.mark p.i) = 0)
    (sameH : D.height (D.mark p.k) = D.ht p.i) (large : D.height (D.mark p.k) < D.ht i) : EmptyRow.activeP Z k j x s := by
  obtain ⟨_,hi,lt,sum,event⟩ := high_turn reg hh adj hp hq eq opp hit act low sameH large
  have rep : D.Represented (row q) := ⟨_,_,_,_,lt,sum⟩
  exact ⟨q,i,b,hq,rep,hi,hit.swap,eq.symm,by rw [opp,Bool.not_not],
    .inr ⟨fun h => hit.2.2.2 (.inl h),⟨q.i,p.i,!q.b,p.b,lt,sum⟩,event⟩⟩


open SharedBits PartnerCharge
theorem high_sub (sameH : D.height (D.mark p.k) = D.ht p.i)
    (large : D.height (D.mark p.k) < D.ht i) :
    ticks D (QSingle.excessEvent Z p k i b) ≤
    ticks D (fun x s => QSingle.excessEvent Z p k i b x s ∧ x (D.mark p.i) ≠ 0) := by
  apply ticks_mono
  intro x s a
  exact ⟨a,fun low => a.1.2.2 (.inl (.inl (.inr
    (high_opposite_paid reg hh adj hp hq eq opp a.1.1 a.2 low sameH large))))⟩

end Reservations.Selection.System.Transfer.CompleteIncidence
#print axioms Reservations.Selection.System.Transfer.CompleteIncidence.high_sub
