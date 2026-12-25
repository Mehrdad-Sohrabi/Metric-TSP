import CloudJointCommittedPrice
import CloudJointReceiptTime
import CloudJointGatherRowsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Running a priced join from each adaptive comparison

The only fixed input beyond the forest, contact and parity records
is a stock of alternative tests and the original price ranking.
The output is a tour in the normalization of the supplied matrix. -/
namespace Reservations.Paper.Cable.Receipt
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1280000
set_option maxRecDepth 9900

abbrev Data (α : Type) := MatrixInput × α × Stock
abbrev dataCode {α : Type} (e : α ↪ List Bool) :=
  encPair matrixEncoding (encPair e stockCode)

def tour {α : Type} (dispatch : α × History → Dispatch) (run : α → Result)
    (p : Data α) :=
  let ans := run p.2.1
  let doc := issue (p.2.2,dispatch (p.2.1,ans.1),ans)
  Reservations.Price.run (p.1,chargeRows dispatch run p.2.1,doc)

def bridge : Data Board.Board → List ℕ :=
  tour (fun q => Board.agenda q.1 q.2) Board.run

def spine : Data PathBoard.Plan → List ℕ :=
  tour (fun q => PathBoard.dispatch q.1 q.2) PathBoard.run

def fromRoster (x : Data PathBoard.Roster) :=
  spine (x.1,PathBoard.preparePlan x.2.1,x.2.2)

section
attribute [local irreducible] encPair encList encNat encRat encUnary issue chargeRows

theorem tour_poly {α : Type} {e : α ↪ List Bool} {dispatch : α × History → Dispatch}
    {run : α → Result} (hd : ComputableInPolyTime dispatch (encPair e historyCode) dispatchCode)
    (hr : ComputableInPolyTime run e answerCode) :
    ComputableInPolyTime (tour dispatch run) (dataCode e) natEncoding := by
  have q := fst matrixEncoding (encPair e stockCode)
  have u := snd matrixEncoding (encPair e stockCode)
  have a := hr.comp u.fst'
  have d := hd.comp (u.fst'.prod a.fst')
  have chosen := issue_poly.comp (u.snd'.prod (d.prod a))
  have paying := (chargeRows_poly hd hr).comp u.fst'
  exact Reservations.Price.run_poly.comp (q.prod (paying.prod chosen))

theorem bridge_poly :
    ComputableInPolyTime bridge (dataCode Board.boardCode) natEncoding :=
  tour_poly Board.agenda_poly Board.run_poly

theorem spine_poly :
    ComputableInPolyTime spine (dataCode PathBoard.planCode) natEncoding :=
  tour_poly PathBoard.dispatch_poly PathBoard.run_poly

theorem fromRoster_poly :
    ComputableInPolyTime fromRoster (dataCode PathBoard.rosterCode) natEncoding := by
  have q := fst matrixEncoding (encPair PathBoard.rosterCode stockCode)
  have u := snd matrixEncoding (encPair PathBoard.rosterCode stockCode)
  exact spine_poly.comp (q.prod ((PathBoard.preparePlan_poly.comp u.fst').prod u.snd'))

end
end Reservations.Paper.Cable.Receipt
#print axioms Reservations.Paper.Cable.Receipt.bridge_poly
#print axioms Reservations.Paper.Cable.Receipt.fromRoster_poly
