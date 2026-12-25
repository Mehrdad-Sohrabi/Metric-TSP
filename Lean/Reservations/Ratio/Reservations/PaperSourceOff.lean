import Reservations.PaperSourceOffMean
import Reservations.PaperSourceTail

/-!
# The represented lower donor at a double residual

If both potential triples are obstructed, the lower mark is the
residual plus the common witness mark. It is doubly represented
through that very witness. Its layout is then necessarily one of the
six checked double layouts.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

theorem double_lower_layout (Z : D.Family) {i : J}
    {r : A} (P : ResidualPair D r) (eq : D.mark i = r + D.mark P.k) :
    ∃ p : D.Doubled i, Z i = .double p ∧ p.i = P.k := by
  have first : D.mark i = D.value P.k (!P.d) + D.value P.t P.e := by
    refine eq.trans ((congrArg (· + D.mark P.k) P.left).trans ?_)
    rw [add_right_comm,D.mark_partner]
  have second : D.mark i = D.value P.k (!(!P.d)) + D.value P.z P.f := by
    refine eq.trans ((congrArg (· + D.mark P.k) P.right).trans ?_)
    rw [add_right_comm,D.mark_partner]
  have h : D.Double i :=
    ⟨P.k,P.t,P.z,!P.d,P.e,P.f,P.tk,P.zk,first,second⟩
  cases Z i with
  | empty no => exact (no (D.double_repr _ h)).elim
  | single q => exact (q.single h).elim
  | double p =>
    exact ⟨p,rfl,D.inj (D.unique_top (D.repr_top _ _ p.lt p.left) (D.repr_top _ _ P.tk first))⟩

theorem double_mark_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (no : ¬D.Represented (D.mark q.k))
    (tw : twice D (row q)) (hβ : (w.numbers j).β ≤ 32)
    (b C : Bool) : bSide w q b C := by
  obtain ⟨P⟩ := tw.pair
  by_cases e : D.mark q.i = row q + D.mark P.k
  · obtain ⟨p,hp,eq⟩ := double_lower_layout Z P e
    rw [←eq] at e
    apply lower_off_B reg hh Z w q hpc top p hp e _ b C
    unfold off_target
    split <;> norm_num <;> linarith
  exact double_B_regular reg hh Z w hw ht q hpc top no P e hβ b C

theorem double_paired_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (P : ResidualPair D (row q))
    (e : D.mark q.i = row q + D.mark P.k)
    (hL : number (Z q.i).code = 320 ∨ number (Z q.i).code = 321)
    (hβ : (w.numbers j).β ≤ 56) (b C : Bool) : bSide w q b C := by
  obtain ⟨p,hp,eq⟩ := double_lower_layout Z P e
  rw [←eq] at e
  apply lower_off_B reg hh Z w q hpc top p hp e _ b C
  rw [←hp,off_target,ite_eq_left hL]
  norm_num
  exact hβ

end Reservations.Selection.System.Transfer

#print axioms Reservations.Selection.System.Transfer.double_plain_B
#print axioms Reservations.Selection.System.Transfer.double_mark_B
