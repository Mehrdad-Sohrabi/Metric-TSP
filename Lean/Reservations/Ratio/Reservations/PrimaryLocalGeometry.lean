import Reservations.PrimaryLocalCensus
/-!
# Geometric consequences of the extreme tallies in the double panel

A mark obtained by adding H or K to an upper slot is unrepresented.
When the other donor has a short representation, its witness is
strictly below the panel pivot. This removes two more extreme rows.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel
open Finset Parity Classical LocalBits
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j} (P : ResidualPair D (row q))
    (reg : D.Regular) (hh : D.Distinct)

include hh
theorem pivot_mark_off {m : J} (b : Bool) (lt : D.ht m < D.ht P.k)
    (off : D.Nonslot (D.mark P.k + D.mark m))
    (eq : D.mark q.i = D.value P.k b + D.mark m) : ¬D.Represented (D.mark q.i) := by
  rintro ⟨k,t,c,d,sm,rep⟩
  have top : D.Top (D.ht P.k) (D.mark q.i) := by
    rw [eq]
    exact top_add_below (D.top _ _) (fun l hl => D.mark_lower m l (lt.le.trans hl))
  have same := D.inj (D.unique_top (D.repr_top _ _ sm rep) top)
  subst k
  have e := cancel_left rep
  rw [eq,add_right_comm] at e
  by_cases h : c = b
  · rw [h,double_zero,zero_add] at e
    exact hh.sep _ _ _ e
  rw [bool_neP h,D.partner] at e
  exact off _ _ e

theorem pivot_h (b : Bool) (eq : D.mark q.i = D.value P.k b + D.mark P.t) :
    ¬D.Represented (D.mark q.i) := by
  apply pivot_mark_off P hh b P.tk _ eq
  rw [P.owner,add_right_comm,D.mark_partner]
  exact fun i d => slot_add_slot_ne hh _ _ i _ _ d

theorem pivot_k (b : Bool) (eq : D.mark q.i = D.value P.k b + D.mark P.z) :
    ¬D.Represented (D.mark q.i) := by
  apply pivot_mark_off P hh b P.zk _ eq
  rw [P.owner,add_assoc,D.mark_partner]
  exact fun i d => slot_add_slot_ne hh _ _ i _ _ d

theorem partner_strict {p : D.SinglePair q.k} (hp : p.k = q.i) :
    p.i ≠ P.k := by
  intro e
  have h := mark_row q hp
  rw [e,add_comm] at h
  by_cases bit : p.b = P.d
  · rw [bit] at h
    exact hh.sep q.i P.t P.e (add_left_cancel (h.symm.trans P.left))
  rw [bool_neP bit] at h
  exact hh.sep q.i P.z P.f (add_left_cancel (h.symm.trans P.right))

include reg
theorem lower_on_short (sh : shortUpper q) : D.Top (D.ht P.k) (D.mark q.i) := by
  obtain ⟨p,hp,lt⟩ := sh
  rw [D.unique_top (D.height_top reg (row_nz q hh)) P.top] at lt
  have lt' := lt.lt_of_ne (fun h => partner_strict P hh hp (D.inj h))
  exact (P.firstShort lt').lower_top hp

theorem short_four (sh : shortUpper q) {t : Shape} (eq : D.mark q.i = value P t)
    (high : t.raw = 2016) :
    D.mark q.i = P.form .UHK ∨ D.mark q.i = P.form .UJHK := by
  have top := lower_on_short P reg hh sh
  have H : D.Below (D.ht P.k) (D.mark P.t) := fun i hi => D.mark_lower P.t i (P.tk.le.trans hi)
  have K : D.Below (D.ht P.k) (D.mark P.z) := fun i hi => D.mark_lower P.z i (P.zk.le.trans hi)
  cases t <;> try contradiction
  · exfalso
    apply (lt_irrefl _ (D.lower_top top _))
    rw [eq]
    exact D.below_add (D.below_add (below_of_top_lt (D.top _ _) P.tk) H) K
  · exfalso
    apply (lt_irrefl _ (D.lower_top top _))
    rw [eq]
    exact D.below_add (D.below_add (below_of_top_lt (D.top _ _) P.zk) H) K
  · left
    exact eq.trans (by simp only [value,Shape.form,ResidualPair.form,RecordForm.expr]; ac_rfl)
  right
  exact eq.trans (by simp only [value,Shape.form,ResidualPair.form,RecordForm.expr]; ac_rfl)

#print axioms pivot_mark_off
#print axioms short_four
end Reservations.Selection.System.Transfer.UpperPanel
