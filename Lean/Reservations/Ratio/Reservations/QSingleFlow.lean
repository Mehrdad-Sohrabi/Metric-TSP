import Reservations.QSingleCredits
import Reservations.QSingleChoose
import Reservations.ZeroNextRCeiling
import Reservations.QHighPaid
/-! # §13. Price the ordinary activations without modifying any endpoint budget -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry PartnerCharge SharedBits
open Isolated (revise)
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

namespace RSingle
def Chosen (reg : D.Regular) (hh : D.Distinct)
    (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j)) :=
  Classical.choose (flex_exists reg hh sel)

include reg hh
theorem full_flow [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (pre : PrimaryRecords Z raw)
    (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j))
    (w : SheetsExact Z raw M) (extra : FlexibleRows Z M)
    (r : Outstanding Z (paid Z raw) M) :
    Words Z (enlarged Z (Isolated.revise Z raw)) := by
  refine w.flow reg hh hg (menus reg hh (w.book reg hh) w extra) (fun _ => after_paid ..)
    (payments reg hh hg pre) ?_ r
  intro j k h C
  obtain ⟨p,hp,un⟩ := single_of_code (Z:=Z) h.facts.1.1
  exact ordinary_room reg hh hp un (sel j p hp) h.actual_path (ceiling reg hh hp) C
end RSingle
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.full_flow
