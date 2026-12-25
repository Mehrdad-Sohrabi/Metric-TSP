import Reservations.PrimaryLocalSafe
/-!
# Restricting the 640 test to the exceptional dependent layout

On either candidate relation an unrepresented upper mark pays
the omitted triples. The other candidate would force that mark
to be unrepresented. Thus the only possible unpaid relation is
J = a′ + H, with the upper donor represented.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.OneLow
open Finset Parity Classical LocalBits UpperPanel OneHigh TwoFlows
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    (reg : D.Regular) (hh : D.Distinct)
    (once : ¬twice D (row q)) (hz : Z j = .single q)

include hh in
theorem second_unrepresented (B : RowPair D (row q))
    (hi : D.ht q.i < D.ht B.u) (no : ¬paired q)
    (eq : D.mark B.u = D.value q.i q.b + D.value B.t (!B.b)) :
    ¬ D.Represented (D.mark q.k) := by
  let S := panel B hi no
  rintro ⟨k,t,b,c,sm,rep⟩
  have same : k = B.u := D.inj (D.unique_top (D.repr_top _ _ sm rep) S.top)
  have bit : b = !B.a := other_bit (S.off hh) rep same
  rw [same,bit] at rep
  have h := cancel_left rep
  rw [show D.mark q.k = D.value B.u (!B.a) +
      (D.value B.t B.b + D.mark B.u + D.value q.i q.b) from S.complement,
    add_right_comm,double_zero,zero_add,eq,←D.mark_partner B.t B.b] at h
  apply hh.sep B.t t c
  rw [←h]
  calc
    _ = (D.value B.t B.b + D.value q.i q.b + (D.value B.t B.b + D.value q.i q.b)) +
        D.mark B.t := by rw [double_zero,zero_add]
    _ = _ := by ac_rfl

include reg hh once hz in
theorem unique_discount (rep : D.Represented (row q))
    (lo : D.ht q.i < D.height (D.mark q.k))
    (discount : ¬paired q → D.Represented (D.mark q.k) → (∃ y, D.mark y = row q) →
      (∃ B : RowPair D (row q), D.mark B.u = D.value q.i (!q.b) + D.mark B.t) →
      1712 < remainingCount Z q → ¬representedPath D j → ZeroData.Limit Z j 640) :
    OneRecord Z q := by
  apply low_pass reg hh once hz rep lo
  rintro no owner ⟨B,rel⟩ high
  have ht : D.Top (D.height (D.mark q.k)) (row q) :=
    top_add_below (D.height_top reg (hh.nz q.k)) (below_of_top_lt (D.top _ _) lo)
  have hi : D.ht q.i < D.ht B.u := lo.trans_eq (D.unique_top ht (D.repr_top _ _ B.lt B.eq))
  have yes : D.Represented (D.mark q.k) := by
    by_contra off
    linarith only [high,with_saving B reg hh hi no once hz off rel]
  exact discount no yes owner ⟨B,rel.resolve_right (fun e => second_unrepresented hh B hi no e yes)⟩ high

#print axioms unique_discount
end Reservations.Selection.System.Transfer.OneLow
