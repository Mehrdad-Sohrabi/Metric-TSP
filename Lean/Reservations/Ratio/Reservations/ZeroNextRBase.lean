import Reservations.ZeroNextRGridCost
/-! # §13. Physical count bounds for the enlarged invoices -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  LowerOne SharedBits PartnerCharge
set_option maxHeartbeats 1100000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

variable {R : Type} (B : RowPair D (row p))
    (lt : D.ht p.i < D.ht B.u) (no : ¬paired p)
    (once : ¬twice D (row p)) (hz : Z j = .single p)
    (lo₀ : low p) {t : LowerOne.Form} (rel : t.fits B)
include reg hh lt no once hz lo₀ rel
theorem lower_cap :
    RSingle.bill Z p ≤ (t.cap (decide (owned p)) : ℝ) := by
  have fr := OneLow.basis_indep B hh lt no
  have original := rel
  unfold Form.fits at rel
  split at rel
  next e =>
    subst t
    apply le_trans _ (Nat.cast_le.mpr (Form.bounds_free (decide (owned p))))
    exact invoice_count reg hh B lt no once hz lo₀ original rel (by
      rintro (_|i)
      · exact D.mark_lower _
      exact OneLow.basis_low B lt i)
      (fun v => v ∘ some) (fun v => v Option.none) (fun _ => rfl) (fun _ => rfl) 16 (by norm_num)
  next e =>
    apply le_trans _ (Nat.cast_le.mpr (Form.bounds t (decide (owned p)) e))
    exact invoice_count reg hh B lt no once hz lo₀ original fr (OneLow.basis_low B lt) id
      (lin (t.bits 0) (t.bits 1) (t.bits 2) (t.bits 3))
      (fun _ => rfl) (fun x => by rw [rel,OneLow.two_planes]) 32 (by norm_num)


end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.lower_cap
