import Reservations.PaperZeroCertificate
import Reservations.TransferZeroShared

/-!
# Type-zero construction without a cut, routing or tight-pair hypothesis

Only three geometric and local probability tests remain. The state
shift is zero here because the subsequent state-price calculation
sets it directly without affecting any initial capacity.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (reg : D.Regular) (hh : D.Distinct)
    [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (ex : TopExclusion D)

structure Checks (Z : D.Family) : Prop where
  neighbors : Neighbor Z
  saving : Discount Z
  high : (chart Z (fun _ => 0)).Positive

include reg hh hg ex

theorem shared_geometry (T : ZeroData Z) (ready : T.Ready) : T.Shared :=
  fun _ _ sp z ne off clash => T.shared_burden reg hh hg ex ready sp z ne off clash

theorem from_checks (h : Checks Z) :
    ∃ T : ZeroData Z, T.Local ∧ T.Ready ∧ T.Edges ∧ T.Small :=
  chart_zero reg hh hg ex h.neighbors h.saving h.high
    (shared_geometry reg hh hg ex _ (chart_ready _ _))

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.from_checks
