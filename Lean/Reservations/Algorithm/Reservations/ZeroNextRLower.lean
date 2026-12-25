import Reservations.ZeroNextRPaid
/-! # §13. The lower ordinary cap includes the additional triple invoices -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  LowerOne SharedBits PartnerCharge
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

variable {r : LowerOne.Form}
    (lt : D.ht p.i < D.ht B.u) (no : ¬paired p)
    (once : ¬twice D (row p)) (lo : low p) (rel : r.fits B)

theorem active (ev : invoice Z p x s) : x (D.mark p.k) = 0 := by
  rcases (invoice_le ev).2 with cut|⟨B,h⟩
  · exact cut.1.1
  exact h.1

include hh hp lt no once lo rel
theorem lower_grid (ev : invoice Z p x s) (top : x (D.value p.k p.c) = x (row p))
    (ha : x (D.value p.i p.b) = x (row p)) :
    countEvent (decide (owned p)) r.block (observe (OneLow.basis B) x)
      (x (D.mark B.u)) (OneHigh.read B s) = 1 := by
  have pre := fun (h : preliminary Z p x s) => LowerOne.realized hh B lt no once hp
    (LowerOne.blocked hh lt no rel) h top ha
  rcases ev with z|⟨⟨off,cut|⟨C,h⟩⟩,ex⟩
  · exact pre z
  · exact pre ⟨off,.inl cut⟩
  rw [C.unique_single hh once B] at h
  have hrow : x (row p) = x (D.value B.u B.a) + x (D.value B.t B.b) :=
    (congrArg x B.eq).trans (map_add _ _ _)
  have up : x (D.value p.i p.b) + x (D.value B.t B.b) = x (D.value B.u B.a) := by
    rw [ha,hrow,add_assoc,double_zero,add_zero]
  unfold countEvent accept
  rw [show observe (OneLow.basis B) x 0 + observe (OneLow.basis B) x 2 = _ from up]
  apply ite_eq_left
  refine Bool.and_eq_true_iff.mpr ⟨bool_neg (fun cover => off ?_),Bool.or_eq_true_iff.mpr (.inr ?_)⟩
  · rw [hp]
    exact owner_paid p x s (top.trans hrow) (ha.trans hrow) h.1 cover
  have sg := h.2.2.2
  unfold evenSigns at sg
  rw [flip_flag] at sg
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.2.1,decide_eq_true h.2.2.1⟩,
      beq_iff_eq.mpr (parity₁ _ _ _ sg)⟩,bool_neg ?_⟩
  intro yes
  have u := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1
  have g : s p.k = p.c := of_decide_eq_true u.2
  have safe := (ex.resolve_left (not_not.mpr g)).2
  exact (safe.resolve_left (fun y => lo.ne' y)) B r rel u.1

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.lower_grid
