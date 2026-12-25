import Reservations.DonorPivot
import Reservations.DonorRestore
import Reservations.DonorUpperBill

/-! # §13, the opposite endpoint of a complete pair -/
noncomputable section
namespace Reservations.Selection.System.Transfer.EmptyRow
open Finset Parity LocalBits Classical FixedShares DonorTickets SharedBits
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {i j k l : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (no : ¬D.Represented (row p))
    (e : D.mark j = D.mark k + D.value i b)

include reg hh adj no e
theorem opposite (q : D.SinglePair k) :
    p.i ≠ i ∧ D.Represented (row q) ∧ paired q := by
  obtain ⟨hi,hb,hm⟩ := complete reg hh adj q no e
  have ne : p.i ≠ i := by
    intro eq
    rw [row,eq,add_comm] at hm
    exact hh.sep _ _ _ ((cancel_left hm.symm).symm.trans ((add_comm _ _).trans (D.mark_partner _ _)))
  have sum := lower_sum reg hh adj.symm q p (cancel_right e).symm
  refine ⟨ne,?_,?_⟩
  · rw [sum]
    exact D.repr_pair (fun h => ne (D.inj h)) _ _
  refine ⟨p.i,p.b,?_⟩
  rw [← (upper_opposite reg hh adj p q).1,hi,add_comm]
  exact cancel_left hm.symm

theorem neighbor_exclusion (q : D.SinglePair k) (r : D.SinglePair l)
    (other : Adj Z j l) {u : J} {v : Bool} (f : D.mark j = D.mark l + D.value u v)
    (diff : k ≠ l) (a : live Z j k i b x s) (c : live Z j l u v x s) : False := by
  have hm := (complete reg hh adj q no e).2.2
  have hn := (complete reg hh other r no f).2.2
  have eq := hh.inj (hm.symm.trans hn)
  subst u
  have same := a.2.1.2.2.2.2.2.symm.trans c.2.1.2.2.2.2.2
  subst v
  exact diff (hh.inj (add_right_cancel (e.symm.trans f)))

end Reservations.Selection.System.Transfer.EmptyRow
