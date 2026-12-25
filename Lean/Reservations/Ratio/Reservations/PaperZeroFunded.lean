import Reservations.PaperZeroSmall
import Reservations.TransferZeroVertex

/-!
# The first Hall flow from local geometric tests

The sparse graph bound and the one-vertex route bound come from
the cographic representation. The remaining inputs at type zero
involve local costs, neighbors, and the tight-pair configuration.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {Z : D.Family} (T : ZeroData Z)
    (reg : D.Regular) (hh : D.Distinct) {l : I → V × V} (hg : Represents l D.raw univ)
    (ex : TopExclusion D) {raw : J → ℕ} {c : PathHall.Room J}

include reg hh hg ex

theorem geometric (ready : T.Ready) (H : T.Edges) (small : T.Small) : T.Test :=
  T.tested reg hh ex ready H small (T.single_vertex reg hh hg ex ready)
    (sparse_marked reg hh hg) (sparse_pivots reg hh hg)

theorem enough (ready : T.Ready) (H : T.Edges) (small : T.Small) (pay : T.Local)
    (pr : T.PriceTest raw c) (path : PathHall.Fits (FixedShares.demand Z) c) :
    FixedShares.Funded Z raw :=
  T.funded reg hh ex pay (T.geometric reg hh hg ex ready H small) pr path

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.enough
