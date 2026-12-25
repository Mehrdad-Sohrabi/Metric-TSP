import Reservations.ProposalTodayInterpolate
import Reservations.Rates
import Reservations.Sites

/-! # Exact endpoint tests for all 151 full head-price rows in §8

The first 76 rows are used for the surviving cells. The remaining rows
are needed for the ordinary activation of removed members. A row's slope
only affects the auxiliary bound at the second tip. It does not alter
the price itself.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Column
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def slope (r : ℚ) : ℚ := if r ≤ 0.18 then 3.1 else 3.6
def checkRow (z : Sites.HeadRow) := decide (0 < z.K ∧ z.hi ≤ 0.24) &&
  checks 0 z.K (slope z.hi) && checks z.hi z.K (slope z.hi)


set_option maxHeartbeats 85000000 in
theorem chunk0 : (Sites.headRows.take 26).all checkRow = true := by decide +kernel

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.chunk0
