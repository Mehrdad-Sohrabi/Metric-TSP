import Reservations.ProposalTodayAssignedInterval
import Reservations.Rates
import Reservations.Low
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
open Vertex
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

/-! # Exact tests for the low-member rows of the head table -/
def C (l : ℚ) := if l < 0.12 then (0.97:ℚ) else 1
def eta (l : ℚ) := if l < 0.06 then (0.98:ℚ) else 1
def flag (l : ℚ) := if l < 0.175 then (0:ℚ) else 1
def loRatio (l : ℚ) := ((0.845-l)/2-l)/(0.15-l/2)
def hiRatio (l E : ℚ) := if l < 0.175 then ((0.845-l)/2-E)/(0.25-E/2) else 1
def checkAt (z : Sites.HeadRow) (e : ℚ) :=
  test z.lo e (Column.K / z.assigned) (C z.lo) (eta z.lo) (flag z.lo)
    (loRatio z.lo) (hiRatio z.lo z.hi)

def rowTest (z : Sites.HeadRow) := checkAt z z.lo && checkAt z z.hi

set_option maxHeartbeats 90000000 in
theorem chunk0 : (Sites.headRows.take 22).all rowTest = true := by decide +kernel

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.chunk0
