import Reservations.DonorGroup
import Reservations.IsoTodayCensus

/-!
# §13, an omitted primary on an edge of an unrepresented row

If the common upper mark is zero and the lower mark is also zero,
noncoverage forces the lower sign to be positive. For unequal heights
this gives the active triple at the other owner, with the singleton
above the first lower slot. This is the event used by the third
paragraph of the omission argument.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.EmptyRow
open Finset Parity Classical FixedShares
set_option maxHeartbeats 3100000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (no : ¬D.Represented (row p))
    (hp : Z j = .single p) (hq : Z k = .single q)

include reg hh
theorem higher (mark : row p = D.mark i)
    (diff : D.height (D.mark p.k) ≠ D.ht p.i) :
    D.ht p.i < D.ht i ∧ D.height (D.mark p.k) < D.ht i := by
  have top := D.height_top reg (hh.nz p.k)
  have bounds : D.Below (D.ht i) (row p) := mark.symm ▸ D.mark_lower i
  unfold row at bounds
  rcases lt_or_gt_of_ne diff with lo|hi
  · rw [add_comm] at bounds
    have t := top_add_below (D.top p.i p.b)
      (show D.Below (D.ht p.i) (D.mark p.k) from fun m hm => top.1 _ (lo.trans_le hm))
    have lt := D.lower_top t bounds
    exact ⟨lt,lo.trans lt⟩
  have lt := D.lower_top (top_add_below top (value_below_of_lt (D:=D) p.b hi)) bounds
  exact ⟨hi.trans lt,lt⟩

include adj no hp hq
theorem lower_positive (hit : live Z j k i b x s) (act : x (D.mark p.k) = 0)
    (low : x (D.mark p.i) = 0) : D.PositiveC x s p.i p.b := by
  obtain ⟨_,val,sign⟩ := positive reg hh adj hq no hit act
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
  obtain ⟨eq,opp,mark⟩ := complete reg hh adj q no hit.2.1.2.2.1
  obtain ⟨same,up⟩ := upper_opposite reg hh adj p q
  have lt := higher reg hh mark diff
  have lc := lower_positive reg hh adj no hp hq hit act low
  have uc := positive reg hh adj hq no hit act
  have sign : s q.k ≠ !q.c := by
    have su : s q.k = q.c := by simpa only [same,up,Bool.not_not] using uc.2.2
    rw [su]; cases q.c <;> decide
  have ss : s q.i = !q.b := by rw [eq,opp,Bool.not_not];exact hit.2.1.2.2.2.2.2
  refine ⟨lt.1,by rw [←same,eq];exact lt.2,by rw [eq];exact lt.1,?_,?_⟩
  · have h := lower_sum reg hh adj.symm q p (cancel_right hit.2.1.2.2.1).symm
    rw [h,eq,opp,Bool.not_not,add_comm]
  refine ⟨by rw [←same];exact act,by rw [eq];exact hit.2.1.2.2.2.1,low,?_⟩
  simp only [evenSigns,sign,ss,lc.2.2,decide_false,decide_true,pop]
  decide

end Reservations.Selection.System.Transfer.EmptyRow
#print axioms Reservations.Selection.System.Transfer.EmptyRow.turn
