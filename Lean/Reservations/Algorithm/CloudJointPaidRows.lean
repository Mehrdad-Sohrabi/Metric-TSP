import CloudJointProbePanel
import CloudJointProbeTime
import CloudJointMarkerAnswer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The edge list submitted for repair

The final reconstruction supplies all fixed links and occurrences.
Append the ordinary kept list in the order returned by the pass. -/
namespace Reservations.Paper.Cable
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 825000
set_option maxRecDepth 9200
abbrev Result := History × Rows

def paidRows (build : Routine) (ans : Result) :=
  initEdges ans.1 build ++ ans.2

def chargeRows {α : Type} (dispatch : α × History → Dispatch)
    (run : α → Result) (b : α) :=
  let ans := run b
  paidRows (unpack (fill (dispatch (b,ans.1)) ans.1)) ans

def Board.paying := chargeRows
  (fun q : Board.Board × History => Board.agenda q.1 q.2) Board.run

def PathBoard.paying := chargeRows
  (fun q : PathBoard.Plan × History => PathBoard.dispatch q.1 q.2) PathBoard.run

def MarkerPass.paying (b : MarkerPass.Program) :=
  paidRows (MarkerPass.build (b,(MarkerPass.run b).1)) (MarkerPass.run b)

section
attribute [local irreducible] encPair encList encUnary encNat

theorem paidRows_poly :
    ComputableInPolyTime (fun q : Routine × Result => paidRows q.1 q.2)
      (encPair routineCode answerCode) linksCode := by
  have t := fst routineCode answerCode
  have r := snd routineCode answerCode
  exact (listAppend indexCode).comp ((initEdges_poly.comp (t.prod r.fst')).prod r.snd')

theorem chargeRows_poly {α : Type} {e : α ↪ List Bool} {dispatch : α × History → Dispatch}
    {run : α → Result} (hd : ComputableInPolyTime dispatch (encPair e historyCode) dispatchCode)
    (hr : ComputableInPolyTime run e answerCode) :
    ComputableInPolyTime (chargeRows dispatch run) e linksCode := by
  have data := hd.comp ((ComputableInPolyTime.id' : ComputableInPolyTime
    (fun x : α => x) e e).prod hr.fst')
  have pack := unpack_poly.comp (fill_poly.comp (data.prod hr.fst'))
  exact paidRows_poly.comp (pack.prod hr)

theorem Board.paying_poly : ComputableInPolyTime Board.paying Board.boardCode linksCode :=
  chargeRows_poly Board.agenda_poly Board.run_poly

theorem PathBoard.paying_poly :
    ComputableInPolyTime PathBoard.paying PathBoard.planCode linksCode :=
  chargeRows_poly PathBoard.dispatch_poly PathBoard.run_poly

theorem MarkerPass.paying_poly :
    ComputableInPolyTime MarkerPass.paying MarkerPass.programCode linksCode := by
  have b : ComputableInPolyTime (fun x : MarkerPass.Program => x)
      MarkerPass.programCode MarkerPass.programCode := id'
  have rr := MarkerPass.run_poly
  exact paidRows_poly.comp ((MarkerPass.build_poly.comp (b.prod rr.fst')).prod rr)

end
noncomputable section
open Finset TSPGap RecursiveTSP.Pricing Incidence Incidence.Plan
open Attachments Attachments.Connectors Ranked

theorem MarkerPass.paying_spec {n M m k : ℕ} {P : Plan n M} {D : SiteData P m k}
    {pos rk : (Fin k → Action) → Fin k → ℕ}
    {b : MarkerPass.Program} (V : SiteValidTimed D pos rk) (ok : MarkerPass.Inputs D b) :
    let a := read k (MarkerPass.run b).1
    Copies ((V.tests a).keep (V.family.KC a)) (MarkerPass.paying b) := by
  obtain ⟨_,kept,_⟩ := MarkerPass.verified V ok
  exact (ok.core _).append kept

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.MarkerPass.paying_spec
#print axioms Reservations.Paper.Cable.MarkerPass.paying_poly
#print axioms Reservations.Paper.Cable.Board.paying_poly
#print axioms Reservations.Paper.Cable.PathBoard.paying_poly
