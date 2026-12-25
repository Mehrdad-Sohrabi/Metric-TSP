import Reservations.DonorAdvanceSky

/-! # §13. High ordinary incidence counts, retaining the peer's first triple -/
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

def screen (x d y h m : F) (p a b : Bool) : Bool :=
  !strictCover x m d p a && !strictCover y m h (!p) b &&
  !(decide (m=0) && decide (d=0) && (p != a) && (p || decide (h≠0)))

def charge (cert up : Bool) (x : F) (z : PanelState) (d : F) (s : Coins) : ℕ :=
  let u := z none
  let c := z (some 0)
  let h := z (some 1)
  let f := z (some 2)
  let k := z (some 3)
  let m := x + res z
  let p := s 0
  let a := s 1
  let w := s 2
  let b := s 3
  let g := s 4
  let test := if up then
      decide (u=0) && decide (c+f=0) && w && screen x d c h m p a b
    else decide (c=0) && decide (h=0) && b && screen x d u (c+f) m p a w
  if test && !(decide (m=0) && accepted cert false true u c h f k d p a w b g) then 1 else 0

set_option maxHeartbeats 135000000 in
theorem fee_check (t : Option Shape) (no : t ≠ some .fu) (up : Bool) :
    grid (charge (certifiedAt t) up 0) t + grid (charge (certifiedAt t) up 1) t ≤ fee t up := by
  cases t with
  | none => cases up <;> decide +kernel
  | some u => cases u <;> cases up <;> first | contradiction | decide +kernel

theorem down_live : ∀ cert : Bool, ∀ u f k d : F, ∀ p a w g : Bool,
    accepted cert false true u 0 0 f k d p a w true g = true →
    strictCover u 0 f (!p) w ≠ true → f = 0 ∧ (w = true ↔ p = true) := by
  decide +kernel

theorem peer_first : ∀ y h k : F, ∀ p a b g : Bool,
    strictCover y 0 h (!p) b ≠ true → p ≠ a → p = true ∨ h ≠ 0 →
    LowerPanel.pass y h 0 0 0 k (!p) b a true g = true := by
  decide +kernel

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.fee_check
