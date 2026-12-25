import Reservations.PaperRecordShapes

/-!
# A long represented upper donor excludes the 2016 ledger
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1350000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

theorem long_off (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    {N : ℕ} {Z : D.Family} (r : HighRecord Z q N)
    (eq : D.height (D.mark q.k) = D.ht q.i)
    (yes : D.Represented (D.mark q.k)) (long : ¬ shortUpper q) : N ≠ 2016 := by
  intro n
  obtain ⟨P,t,_,e⟩ := r.1 n
  have h : D.Top (D.ht q.i) (D.mark q.k) := by rw [← eq];exact D.height_top reg (hh.nz _)
  obtain ⟨p,pk,pc⟩ := single_partner h yes (row_off q)
  have a : row q = D.value p.i p.b + D.mark q.i := by
    rw [row,p.pair,pk,pc,add_assoc,add_comm (D.value _ (!q.b)),D.partner]
  have z : D.Top (D.ht P.k) (row q) := D.repr_top _ _ P.tk P.left
  have high : D.ht P.k = D.height (row q) := D.unique_top z (D.height_top reg (row_nz q hh))
  have le : D.Below (D.ht P.k+1) (D.mark q.i) := by
    have c : D.Below (D.ht P.k+1) (D.value P.t P.e) :=
      fun _ b => (D.top _ _).1 _ ((Nat.succ_le_succ P.tk.le).trans b)
    have f : D.Below (D.ht P.k+1) (D.value P.z P.f) :=
      fun _ b => (D.top _ _).1 _ ((Nat.succ_le_succ P.zk.le).trans b)
    have i : D.Below (D.ht P.k+1) (D.mark P.t) :=
      fun _ b => D.mark_lower _ _ (P.tk.le.trans (Nat.le_succ _ |>.trans b))
    have k : D.Below (D.ht P.k+1) (D.mark P.z) :=
      fun _ b => D.mark_lower _ _ (P.zk.le.trans (Nat.le_succ _ |>.trans b))
    have u := (D.top P.k P.d).1
    rw [e]
    cases t <;> simp only [ResidualPair.form,RecordForm.expr] <;>
      repeat' first | assumption | apply D.below_add
  have l := D.below_add z.1 le
  rw [cancel_right a] at l
  exact long ⟨p,pk,(Nat.le_of_lt_succ (D.lower_top (D.top _ _) l)).trans_eq high⟩

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.long_off
