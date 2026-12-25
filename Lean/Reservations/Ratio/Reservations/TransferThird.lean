import Reservations.TransferPrimaryZero

/-!
# The third strict omission in the primary count

For a represented residual strictly above the upper donor mark,
write the paired slot as b. If the lower donor is positive in C,
the mark of b is nonzero and the upper donor is uncovered, the
residual owner must pay its own strict event. The test below does
not need a prior choice of residual owner.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M : J} {d : Bool}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)

/- Every strict owner is the residual mark. -/
include reg hh in
theorem strict_owner (h : strict Z j x s) :
    ∃ k, D.mark k = row q ∧ ¬(Z k).protectedAt x s ∧ D.PositiveC x s q.k (!q.c) := by
  obtain ⟨k,i,b,lt,ev,off,_⟩ := h
  obtain ⟨rfl,rfl⟩ := strict_slot reg hh q ev.2.2.1 lt
  exact ⟨k,((row_identity q).trans (cancel_right ev.2.2.1)).symm,off,ev.2.2.2⟩

include reg hh in
theorem third_lock (Z : D.Family) (lt : level D q.k < D.ht q.i)
    (e : D.mark q.k + D.mark q.i = D.value M d)
    (mark : D.mark k = row q) (off : x (D.mark M) ≠ 0) :
    locked Z k x := by
  have top : D.Top (D.ht q.i) (D.mark k) := by
    rw [mark,row,add_comm]
    exact top_add_below (D.top _ _) (fun l hl => (D.height_top reg (hh.nz q.k)).1 _
      (lt.trans_le hl))
  have low : D.ht M < D.ht q.i := by
    apply D.lower_top (D.top M d)
    rw [← e]
    exact D.below_add (fun l hl => (D.height_top reg (hh.nz q.k)).1 _ (lt.trans_le hl))
      (D.mark_lower _)
  have eq : D.mark k = D.value q.i (!q.b) + D.value M d := by
    rw [mark,row,← e,← D.mark_partner]
    calc
      _ = D.mark q.k + D.value q.i q.b + (D.mark q.i + D.mark q.i) := by rw [double_zero,add_zero]
      _ = _ := by abel
  have rep : D.Represented (D.mark k) := ⟨_,_,_,_,low,eq⟩
  have no : D.Nonslot (D.mark k + D.value q.i q.b) := by
    rw [mark,row,add_assoc,double_zero,add_zero]
    exact hh.sep _
  cases hp : Z k with
  | empty n => exact (n rep).elim
  | single p =>
    have part := p.pair.trans (add_comm _ _)
    have hk := D.inj (D.unique_top (D.repr_top _ _ p.earlier part) top)
    have use := other_bit no part hk
    rw [hk,use] at part
    have hi := (D.slot_unique hh (add_left_cancel (part.symm.trans eq))).1
    exact ⟨p,hp,by rw [hi];exact off⟩
  | double P =>
    obtain ⟨p,_⟩ := single_partner top rep no
    exact (p.single ⟨P.i,P.k,P.l,P.d,P.b,P.c,P.lt,P.lt',P.left,P.right⟩).elim

include reg hh in
theorem third_omission (hz : Z j = .single q) (lt : level D q.k < D.ht q.i)
    (e : D.mark q.k + D.mark q.i = D.value M d) (a : D.PositiveC x s q.i q.b)
    (off : x (D.mark M) ≠ 0) (openK : ¬(Z q.k).protectedAt x s) :
    ¬strict Z j x s := by
  rintro ⟨k,i,b,hl,ev,_,test⟩
  obtain ⟨rfl,rfl⟩ := strict_slot reg hh q ev.2.2.1 hl
  have mark : D.mark k = row q := ((row_identity q).trans (cancel_right ev.2.2.1)).symm
  have top : D.Top (D.ht q.i) (D.mark k) := by
    rw [mark,row,add_comm]
    exact top_add_below (D.top _ _) (fun l h => (D.height_top reg (hh.nz q.k)).1 _
      (lt.trans_le h))
  have low : level D q.k < level D k :=
    lt.trans_eq (D.unique_top top (D.height_top reg (hh.nz _)))
  exact (test.resolve_left (unlocked hz a.1)).2
    ⟨third_lock reg hh q Z lt e mark off,q.k,q.i,q.b,low,
      ⟨ev.2.1,ev.2.2.2.1,mark,a⟩,openK⟩

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.third_omission
