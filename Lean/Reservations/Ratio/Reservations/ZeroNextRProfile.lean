import Reservations.ZeroNextRCount
import Reservations.DonorNextExactCatalog
/-! # §13. Canonical R profiles and all three compatible matches -/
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

set_option maxHeartbeats 32000000

def atSlot (up : Bool) (s : SingleSheet) : Port :=
  (if up then s.upper else s.lower).side.port

def lowRef (up : Bool) : LowerOne.Form → Port
  | .free => (atSlot up ((LowerOne.Index.r000000).sheet false))
  | .d0101 => (atSlot up ((LowerOne.Index.r010100).sheet false))
  | .d0110 => (atSlot up ((LowerOne.Index.r011000).sheet false))
  | .d0111 => (atSlot up ((LowerOne.Index.r011100).sheet false))
  | .d1001 => (atSlot up ((LowerOne.Index.r100100).sheet false))
  | .d1011 => (atSlot up ((LowerOne.Index.r101100).sheet false))
  | .d1101 => (atSlot up ((LowerOne.Index.r110100).sheet false))
  | .d1111 => (atSlot up ((LowerOne.Index.r111100).sheet false))

def highRef (up : Bool) : HighExact.Form → Port
  | .free => (atSlot up ((HighExact.Index.r000000).sheet false))
  | .d0101 => (atSlot up ((HighExact.Index.r010100).sheet false))
  | .d0110 => (atSlot up ((HighExact.Index.r011000).sheet false))
  | .d0111 => (atSlot up ((HighExact.Index.r011100).sheet false))
  | .d1001 => (atSlot up ((HighExact.Index.r100100).sheet false))
  | .d1011 => (atSlot up ((HighExact.Index.r101100).sheet false))
  | .d1101 => (atSlot up ((HighExact.Index.r110100).sheet false))
  | .d1110 => (atSlot up ((HighExact.Index.r111000).sheet false))
  | .d1111 => (atSlot up ((HighExact.Index.r111100).sheet false))

def same (a b : Port) : Prop := a.profile = b.profile ∧ a.profile.counts.isEmpty = false

theorem same.weight {a b c d : Port} (ab : same a b) (cd : same c d) :
    a.weight c = b.weight d := by
  have u := ab.2
  have v := cd.2
  simp only [Port.weight,←ab.1,←cd.1,u,v,Bool.or_self,↓reduceIte,Bool.false_eq_true]

theorem low_profile (r : LowerOne.Index) (o up : Bool) :
    same (atSlot up (r.sheet o)) (lowRef up r.label.form) := by
  cases r <;> cases o <;> cases up <;> exact ⟨rfl,rfl⟩

theorem high_profile (r : HighExact.Index) (o up : Bool) :
    same (atSlot up (r.sheet o)) (highRef up r.label.form) := by
  cases r <;> cases o <;> cases up <;> exact ⟨rfl,rfl⟩

def switch (v : Bits) := ![v 2,v 3,v 0,v 1]

def meet (n : ℕ) (a b : Port) : Prop := a.weight b = n ∧ b.weight a = n

theorem low_meet (r t : LowerOne.Form) :
    t.bits = switch r.bits → meet (charge r true) (lowRef true r) (lowRef true t) := by
  unfold meet
  cases r <;> cases t <;> decide +kernel

theorem high_meet (r : LowerOne.Form) (t : HighExact.Form) (up : Bool) :
    t.bits = (if up then switch r.bits else r.bits) →
    meet (charge r false) (lowRef false r) (highRef up t) := by
  unfold meet
  cases r <;> cases t <;> cases up <;> decide +kernel

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.high_meet
