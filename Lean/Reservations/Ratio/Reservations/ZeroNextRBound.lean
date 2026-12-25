import Reservations.ZeroNextRBase
import Reservations.DonorNextExactActive
/-! # §13. Physical count bounds for the enlarged invoices -/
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

theorem higher_cap (reg : D.Regular) (hh : D.Distinct) (hp : Z j = .single p) (hi : high p)
    (once : ¬twice D (row p)) {r : HighExact.Form} {B : RowPair D (row p)} (rel : r.fits B) :
    bill Z p ≤ (r.cap (decide (owned p)):ℝ) := by
  apply le_trans _ (HighExact.active_count reg hh hp hi once rel)
  apply EmptyRow.counted_mono
  exact fun _ _ a => invoice_le a

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.higher_cap
