import Reservations.DonorAdvanceSky

/-! # §13. Reading the high layout from either orientation

The observed masks realize every assignment on fresh rows. This
distinguishes the twenty-one possible forms, including when viewed
from the other representation.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel.Sky
open Finset Parity Classical LocalBits FixedShares FixedShares.PortLaw
  DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ}
    (reg : D.Regular) (hh : D.Distinct)

include reg in
theorem observes {R : Type} [Fintype R] [DecidableEq R] {r : R → A}
    (fr : D.Fresh r) (w : R → F) : ∃ x : Mask A, observe r x = w := by
  by_contra! h
  have u := D.uniform_atom reg.complete fr w
  simp only [ite_eq_right (h _),D.E_const] at u
  norm_num at u

def bits (t : Option Shape) (z : PanelState) (d : F) : F :=
  match t with
  | some u => u.read z
  | none => d

def turn (z : PanelState) : PanelState :=
  fun i => i.elim (z none + (z (some 0) + z (some 2)))
    ![z (some 2),z (some 3),z (some 0),z (some 1)]

theorem turned (P : ResidualPair D (row q)) (x : Mask A) :
    observe P.swap.rows x = turn (observe P.rows x) := by
  funext i
  cases i with
  | none =>
    change x (D.value P.k (!P.d)) = _
    rw [←D.mark_partner,P.owner,map_add,map_add]
    rfl
  | some i => fin_cases i <;> rfl

include reg hh
theorem realized (fit : Fits P t) (z : PanelState) (d : F) :
    ∃ x : Mask A, observe P.rows x = z ∧ x (D.mark q.i) = bits t z d := by
  cases t with
  | none =>
    let w : Option (Option (Fin 4)) → F := fun i => i.elim d z
    obtain ⟨x,h⟩ := observes reg (r:=adjoin (D.mark q.i) P.rows) fit w
    exact ⟨x,funext fun i => congrFun h (some i),congrFun h none⟩
  | some u =>
    obtain ⟨x,h⟩ := observes reg (P.fresh hh) z
    change D.mark q.i = value P u at fit
    exact ⟨x,h,by rw [fit,form_read,h];rfl⟩

set_option maxHeartbeats 23000000 in
omit reg hh in
private theorem identify (t : Option Shape) (u : Shape)
    (h : ∀ z : PanelState, ∀ d : F, bits t z d = u.read (turn z)) : some u = flipped t := by
  cases t with
  | none => cases u <;> exact absurd h (by decide +kernel)
  | some v => cases v <;> cases u <;> first | rfl | exact absurd h (by decide +kernel)

theorem fits_known (fit : Fits P t) {u : Shape} (e : D.mark q.i = value P.swap u) :
    some u = flipped t := by
  apply identify
  intro z d
  obtain ⟨x,h,y⟩ := realized reg hh fit z d
  rw [←y,e,form_read,turned,h]

theorem Fits.swap (g : Good q) (fit : Fits P t) : Fits P.swap (flipped t) := by
  obtain ⟨u,hu⟩ := available reg hh g P.swap
  cases u with
  | some u =>
    rw [←fits_known reg hh fit (u:=u) hu]
    exact hu
  | none =>
    cases t with
    | none => exact hu
    | some u =>
      have back : P.swap.swap = P := by cases P; simp [ResidualPair.swap]
      have h := fits_known reg hh (P:=P.swap) (t:=none) hu (u:=u) (by rw [back]; exact fit)
      contradiction

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.Fits.swap
