import Reservations.DonorNonempty

/-! # §13, a complete pair with a represented residual -/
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
theorem positive (adj : Adj Z j k) (hq : Z k = .single q)
    (eq : q.i = i) (opp : q.b = !b) (p : D.SinglePair j) (hit : live Z j k i b x s)
    (act : x (D.mark p.k) = 0) : D.PositiveC x s p.k (!p.c) := by
  obtain ⟨same,upperOpp⟩ := upper_opposite reg hh adj p q
  obtain ⟨mark,bit,sign⟩ := hit.2.1.2.2.2
  have low : D.symbol x s q.i q.b = 5 := by
    rw [symbol_five,eq,opp,← D.mark_partner,map_add,mark,bit,sign]
    cases b <;> simp
  have actual : x (D.value q.k q.c) = 0 := by
    have z := hit.2.1.2.1
    rw [q.pair,map_add,(symbol_five.mp low).2.1,zero_add] at z
    exact z
  rw [same] at act
  rw [same,upperOpp,Bool.not_not]
  refine ⟨act,actual,?_⟩
  by_contra neg
  have top : D.symbol x s q.k q.c = 5 := symbol_five.mpr ⟨act,actual,neg⟩
  have key := (key55_iff q x s).mpr ⟨low,top⟩
  apply hit.2.2.2
  left
  have code := adj.facts.1.2
  rw [hq] at code ⊢
  exact protected_of_identical _ (.inl code) (by rw [key];decide)


include adj hq eq opp
theorem owner (p : D.SinglePair j) (e : D.mark j = D.mark k + D.value i b) :
    row p = D.mark i := by
  rw [EmptyRow.lower_sum reg hh adj p q e,eq,opp,add_comm,D.partner]

include hp
theorem lower_positive (hit : live Z j k i b x s) (act : x (D.mark p.k) = 0)
    (low : x (D.mark p.i) = 0) : D.PositiveC x s p.i p.b := by
  obtain ⟨_,val,sign⟩ := positive reg hh adj hq eq opp p hit act
  have up : x (D.value p.k p.c) = 0 := by
    rw [←D.mark_partner,map_add,act,add_zero] at val
    exact val
  have bit := hit.2.1.1
  rw [p.pair,map_add,up,add_zero] at bit
  refine ⟨low,bit,?_⟩
  by_contra neg
  have ns : s p.k ≠ p.c := by rw [sign]; cases p.c <;> decide
  have key := (key55_iff p x s).mpr ⟨symbol_five.mpr ⟨low,bit,neg⟩,
    symbol_five.mpr ⟨act,up,ns⟩⟩
  apply hit.2.2.1
  left
  have paid := adj.facts.1.1
  rw [hp] at paid ⊢
  exact protected_of_identical _ (.inl paid) (by rw [key];decide)

theorem turn (hit : live Z j k i b x s) (act : x (D.mark p.k) = 0)
    (low : x (D.mark p.i) = 0)
    (diff : D.height (D.mark p.k) ≠ D.ht p.i) :
    D.ht p.i < D.ht i ∧ D.height (D.mark q.k) < D.ht q.i ∧
    D.ht p.i < D.ht q.i ∧ row q = D.value q.i (!q.b) + D.value p.i p.b ∧
    Isolated.activeTriple q q.i p.i (!q.b) p.b x s := by
  have mark := owner reg hh adj hq eq opp p hit.2.1.2.2.1
  obtain ⟨same,up⟩ := upper_opposite reg hh adj p q
  have lt := EmptyRow.higher reg hh mark diff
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


theorem opposite_paid (hit : live Z j k i b x s) (act : x (D.mark p.k) = 0)
    (low : x (D.mark p.i) = 0)
    (diff : D.height (D.mark p.k) ≠ D.ht p.i) : EmptyRow.activeP Z k j x s := by
  obtain ⟨_,hi,lt,sum,event⟩ := turn reg hh adj hp hq eq opp hit act low diff
  have rep : D.Represented (row q) := ⟨_,_,_,_,lt,sum⟩
  exact ⟨q,i,b,hq,rep,hi,hit.swap,eq.symm,by rw [opp,Bool.not_not],
    .inr ⟨fun h => hit.2.2.2 (.inl h),⟨q.i,p.i,!q.b,p.b,lt,sum⟩,event⟩⟩

end Reservations.Selection.System.Transfer.CompleteIncidence
#print axioms Reservations.Selection.System.Transfer.CompleteIncidence.opposite_paid
