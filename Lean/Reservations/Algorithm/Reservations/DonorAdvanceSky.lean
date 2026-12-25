import Reservations.DonorAdvanceMixed

/-! # §13. High residuals with two representations

Orient the five rows as U,C,H,F,K. The opposite upper slot is U+C+F.
An absent shape denotes a sixth independent coordinate D. The form F+U
will be excluded geometrically at ordinary incidences.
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

def flipped : Option Shape → Option Shape
  | some .fh => some .ck
  | some .ck => some .fh
  | some .cfh => some .cfk
  | some .cfk => some .cfh
  | some .hu => some .cfku
  | some .cfku => some .hu
  | some .chu => some .cku
  | some .cku => some .chu
  | some .fhu => some .fku
  | some .fku => some .fhu
  | some .cfhu => some .ku
  | some .ku => some .cfhu
  | some .chk => some .fhk
  | some .fhk => some .chk
  | some .hku => some .cfhku
  | some .cfhku => some .hku
  | y => y

def cap : Option Shape → ℕ
  | some u => u.raw
  | none => 1984

def certifiedAt : Option Shape → Bool
  | some u => u.cert
  | none => false

def fee : Option Shape → Bool → ℕ
  | some .fh, true | some .chu, true | some .fhu, true => 768
  | some .cfh, true | some .hu, true | some .cfhu, true => 960
  | some .ck, true | some .cku, true | some .fku, true => 832
  | some .hk, true | some .cfhk, true | none, true => 864
  | some .fh, false | some .cfh, false => 1024
  | some .hu, false | some .chu, false => 1152
  | some .fhu, false | some .cfhu, false => 768
  | _, _ => 896

/-- Identify D in the peer's order (its own slot first, then the singleton). -/
def relation : Option Shape → Bool → HighExact.Form
  | some .fh, true | some .cfhu, false => .d1101
  | some .cfh, _ => .d0101
  | some .fh, false | some .cfhu, true => .d0111
  | some .fu, true | some .chu, false => .d1011
  | some .hu, true => .d0110
  | some .hu, false => .d1001
  | some .fu, false | some .chu, true => .d1110
  | some .fhu, _ => .d1111
  | _, _ => .free

def Fits (P : ResidualPair D (row q)) : Option Shape → Prop
  | some u => D.mark q.i = value P u
  | none => D.Fresh (adjoin (D.mark q.i) P.rows)

def Good (q : D.SinglePair k) : Prop :=
  high q ∧ twice D (row q) ∧ ∀ P : ResidualPair D (row q), D.mark q.i ≠ value P .fu

theorem not_fu (g : Good q) (fit : Fits P t) : t ≠ some .fu := by
  rintro rfl
  exact g.2.2 P fit

theorem available (reg : D.Regular) (hh : D.Distinct) (g : Good q)
    (P : ResidualPair D (row q)) : ∃ t, Fits P t := by
  rcases selected hh P (panel_below P reg hh g.1) with ⟨t,e⟩|f
  · exact ⟨some t,e⟩
  exact ⟨none,f⟩

include reg hh in
theorem gate (g : Good q) (fit : Fits P t) : Gate P (certifiedAt t) false true := by
  refine ⟨?_,by simp,by simp,fun _ => rfl⟩
  cases t with
  | none => intro h; contradiction
  | some u => exact fun h => certified P (panel_below P reg hh g.1) hh u h fit

def grid (test : PanelState → F → Coins → ℕ) : Option Shape → ℕ
  | some u => 8 * ∑ z : PanelState, ∑ s : Coins, test z (u.read z) s
  | none => 4 * ∑ z : Option (Option (Fin 4)) → F, ∑ s : Coins, test (z ∘ some) (z none) s

theorem grid_cap (t : Option Shape) (no : t ≠ some .fu) :
    grid (hits (certifiedAt t) false true) t = cap t := by
  cases t with
  | none => exact free_check
  | some u =>
    have off : (u == .fu) = false := by
      cases u <;> first | rfl | contradiction
    have h := Shape.check u
    rw [off] at h
    exact h

def overlap (cert : Bool) (repeatCell : Bool) (z : PanelState) (d : F) (s : Coins) : ℕ :=
  if z (some 0) + z (some 2) = 0 ∧ (repeatCell = true → res z = 0)
  then hits cert false true z d s else 0

set_option maxHeartbeats 55000000 in
theorem grid_cross (t : Option Shape) (no : t ≠ some .fu) :
    grid (overlap (certifiedAt t) false) t + grid (overlap (certifiedAt t) true) t ≤ cap t := by
  cases t with
  | none => decide +kernel
  | some u => cases u <;> first | contradiction | decide +kernel

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.grid_cross
