import CloudFlexTicket
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Generating request tickets for all sites

Each end has a regular and a supplemental amount. Witness and far
amounts are site-wide. The last flag records a required dormant link,
which is charged separately and has no capacity requirement.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 1700000
set_option maxRecDepth 8800

abbrev EndRates := ℚ × ℚ
abbrev Fees := (EndRates × EndRates) × ℚ × ℚ × Bool
abbrev Entry := (Evaluation × Cells) × Fees

def positiveTicket (b : Ticket) : List Ticket := if 0 < b.2.1 then [b] else []

def dispatch (z : Entry) : List Ticket :=
  let U := z.1.1.2.1.1.1
  let V := z.1.1.2.1.1.2
  let p := z.2.1.1
  let q := z.2.1.2
  positiveTicket (z.1,p.1,0,U) ++ positiveTicket (z.1,q.1,0,V) ++
  positiveTicket (z.1,z.2.2.1,1,[]) ++ positiveTicket (z.1,z.2.2.2.1,2,[]) ++
  positiveTicket (z.1,p.2,3,U) ++ positiveTicket (z.1,q.2,3,V) ++
  (if z.2.2.2.2 then [(z.1,0,4,[])] else [])

def poolList (D : List Entry) := ((D.flatMap dispatch).filter
  (fun b => b.2.2.1 == 0)).map (fun b => b.2.2.2)

end Reservations.Paper.Flex.Measure
