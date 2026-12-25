import Reservations.ZeroNextRMeet
/-! # §13. Allowing every active triple at an ordinary incidence -/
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

def amplified (Z : D.Family) (p : D.SinglePair j) (x : Mask A) (s : J → Bool) :=
  ¬ (Z j).protectedAt x s ∧
    (cutOwner Z p x s ∨ ∃ B : RowPair D (row p), Isolated.activeTriple p B.u B.t B.a B.b x s)

theorem covered (ev : preliminary Z p x s) : amplified Z p x s := by
  obtain ⟨off,cut|⟨B,h,m,n,g,_⟩⟩ := ev
  · exact ⟨off,.inl cut⟩
  exact ⟨off,.inr ⟨B,h,m,n,g⟩⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.covered
