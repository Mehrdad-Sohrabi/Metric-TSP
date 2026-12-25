import Reservations.ZeroNextMenuQ
/-!
# §13. Actual counts and physical availability of the two reductions
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {q : D.SinglePair j} {B : RowPair D (row q)}
    (reg : D.Regular) (hh : D.Distinct)

variable {r : Form} (lt : D.ht q.i < D.ht B.u) (no : ¬paired q)
    (once : ¬twice D (row q)) (hz : Z j = .single q)

theorem first_unrepresented (hh : D.Distinct) (B : RowPair D (row q))
    (lt : D.ht q.i < D.ht B.u) (no : ¬paired q)
    (eq : D.mark B.u = D.mark q.i + D.mark B.t) :
    ¬D.Represented (D.mark q.k) := by
  let S := OneLow.panel B lt no
  rintro ⟨k,t,b,c,sm,rep⟩
  have same : k = B.u := D.inj (D.unique_top (D.repr_top _ _ sm rep) S.top)
  have bit : b = !B.a := other_bit (S.off hh) rep same
  rw [same,bit] at rep
  have h := cancel_left rep
  have tail := S.complement
  change D.mark q.k = D.value B.u (!B.a) +
    (D.value B.t B.b + D.mark B.u + D.value q.i q.b) at tail
  rw [tail,add_right_comm,double_zero,zero_add,eq] at h
  apply slot_add_slot_ne hh B.t q.i t (!B.b) (!q.b) c
  rw [← D.mark_partner,← D.mark_partner,←h]
  ac_rfl

include hh lt no
theorem blocked (rel : r.fits B) (block : r.block = true) :
    ¬D.Represented (D.mark q.k) := by
  cases r <;> try contradiction
  · apply first_unrepresented hh B lt no
    simpa [Form.fits,Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using rel
  · apply OneLow.second_unrepresented hh B lt no
    rw [←D.mark_partner]
    simpa [Form.fits,Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using rel

include reg once hz

theorem count_cap (rel : r.fits B) :
    remainingCount Z q ≤ (r.cap (decide (owned q)) : ℝ) := by
  have fr := OneLow.basis_indep B hh lt no
  have un := blocked hh lt no rel
  unfold Form.fits at rel
  split at rel
  next e =>
    subst r
    apply le_trans _ (Nat.cast_le.mpr (Form.bounds_free (decide (owned q))))
    exact counted reg hh B lt no once hz un rel (by
      rintro (_|i)
      · exact D.mark_lower _
      exact OneLow.basis_low B lt i)
      (fun v => v ∘ some) (fun v => v none) (fun _ => rfl) (fun _ => rfl) 16 (by norm_num)
  next e =>
    apply le_trans _ (Nat.cast_le.mpr (Form.bounds r (decide (owned q)) e))
    exact counted reg hh B lt no once hz un fr (OneLow.basis_low B lt) id
      (lin (r.bits 0) (r.bits 1) (r.bits 2) (r.bits 3))
      (fun _ => rfl) (fun x => by rw [rel,OneLow.two_planes]) 32 (by norm_num)

theorem actual_cap (rel : r.fits B) (rep : D.Represented (row q)) (lo : low q)
    (pick : Pick Z q (raw j)) :
    Paired.current Z raw q ≤ r.cap (decide (owned q)) := by
  have off : ¬ (D.height (D.mark q.k) < D.ht q.i ∧ D.Represented (row q)) :=
    fun h => lo.not_gt h.1
  rw [Paired.current,firstCount,ite_eq_left rep,Isolated.revise_off _ hz off]
  have base : PartnerCharge.changeAt Z raw j = raw j := by
    simp [PartnerCharge.changeAt,hz,PartnerCharge.lowPair,no]
  rw [base,pick.tight (.inl once)]
  exact Nat.ceil_le.mpr (count_cap reg hh lt no once hz rel)

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne

#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.actual_cap
