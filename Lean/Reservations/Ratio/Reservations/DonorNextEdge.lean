import Reservations.DonorNextLocal

/-! # §13. Geometry of the two incidences of one actual edge -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


/-- Keep the singleton label and its two expressions, with the common upper index. -/
structure Edge (p : D.SinglePair j) (q : D.SinglePair k) (i : J) (b : Bool) : Prop where
  same : p.k = q.k
  opposite : p.c = !q.c
  slot : D.mark j = D.mark k + D.value i b
  left : row p = D.value q.i q.b + D.value i b
  right : row q = D.value p.i p.b + D.value i b

include reg hh in
theorem edge (e : Adj Z j k) (p : D.SinglePair j) (q : D.SinglePair k)
    (s : D.mark j = D.mark k + D.value i b) : Edge p q i b :=
  ⟨(upper_opposite reg hh e p q).1,(upper_opposite reg hh e p q).2,s,
    EmptyRow.lower_sum reg hh e p q s, EmptyRow.lower_sum reg hh e.symm q p (cancel_right s).symm⟩

namespace Edge
variable (a : Edge p q i b)
include a

theorem flip : Edge q p i b :=
  ⟨a.same.symm,by rw [a.opposite,Bool.not_not],(cancel_right a.slot).symm,a.right,a.left⟩

theorem label : singletonRow D j k = D.value i b := cancel_left a.slot

theorem p_ne (hh : D.Distinct) (same : p.i = i) : p.b = !b := by
  apply bool_neP
  intro eq
  have bad := a.right
  rw [same,eq,double_zero] at bad
  exact row_nz q hh bad

theorem roleP (hh : D.Distinct) (same : p.i = i) :
    singletonRow D j k = D.value p.i (!p.b) := by
  rw [a.label,a.p_ne hh same,Bool.not_not,same]

theorem owner (hh : D.Distinct) (same : p.i = i) : row q = D.mark p.i := by
  rw [a.right,a.p_ne hh same,same,add_comm,D.partner]

theorem lower (hh : D.Distinct) (same : p.i = i) :
    D.mark p.k + D.mark p.i = D.value q.i q.b := by
  have h := (a.owner hh same).symm
  rw [←cancel_left (show D.mark p.i = D.mark p.k + D.value q.i q.b by
    rw [h,a.same];rfl),add_comm]

theorem p_exclusive (hh : D.Distinct) (same : p.i = i) : q.i ≠ i := by
  intro t
  have u := a.lower hh same
  rw [same,t] at u
  have e := cancel_right u.symm
  rw [D.mark_partner] at e
  exact hh.sep _ _ _ e.symm

theorem oppositeMark (hh : D.Distinct) (same : p.i = i) :
    D.mark k = D.value p.k (!p.c) + (D.mark p.k + D.mark p.i) := by
  rw [a.lower hh same,a.same,a.opposite,Bool.not_not,q.pair,add_comm]

theorem oppositeQ_of_edge (hh : D.Distinct) (same : p.i = i) (rep : D.Represented (row q)) :
    oppositeQ p (category q) :=
  ⟨k,q,a.oppositeMark hh same,a.same.symm,by rw [a.opposite,Bool.not_not],rep,rfl⟩

theorem d_bit (hh : D.Distinct) (same : p.i = q.i) : p.b = !q.b := by
  apply bool_neP
  intro eq
  have r := a.left
  rw [row,same,eq,add_comm (D.mark p.k)] at r
  exact hh.sep _ _ _ (add_left_cancel r)

theorem twice_lower (hh : D.Distinct) (same : p.i = q.i) :
    D.mark p.k + D.mark p.i = D.value i b := by
  have r := cancel_left a.left
  rw [row,a.d_bit hh same,add_assoc,same,add_comm (D.value q.i (!q.b)),D.partner] at r
  rw [same,r]

end Edge

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Edge.lower
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Edge.oppositeQ_of_edge
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Edge.twice_lower
