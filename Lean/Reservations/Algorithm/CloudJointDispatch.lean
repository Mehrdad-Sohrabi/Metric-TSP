import CloudJointKit
import CloudJointSurvey
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Filling the ordinary rows and connector candidates

The Boolean on an ordinary instruction marks a principal row. The
Boolean on a connector instruction is the current side decision of
the network, which is applied only if that connector is active. -/
namespace Reservations.Paper.Cable
open Market Finset
set_option maxHeartbeats 400000

abbrev Command := Bool × PairRow × Supply
abbrev Face := Entry × Flex.Index × Bool
abbrev Dispatch := Rows × List Band × List Command × List Face

def unmask (m : Mask) : City :=
  (List.range m.length).filter fun i => m.getD i false

def command (r : Command) : OutputRow :=
  if r.1 then (r.2.1,[])
  else
    let paid := orderFrom r.2.2
    ((unmask paid.1,r.2.1.2.1,paid.2.2.2.1),paid.2.2.2.2.2)

def turn (r : Face) : Entry :=
  (r.1.1,(r.1.2.1.1,r.2.1,r.1.2.1.2.2.2,r.1.2.1.2.2.1),r.1.2.2)

def showSide (s : History) (r : Face) : Entry :=
  if live s r.1 && r.2.2 then turn r else r.1

def fill (p : Dispatch) (s : History) : Sheet :=
  (p.1,p.2.1,p.2.2.1.map command,p.2.2.2.map (showSide s))

def runDispatch {α : Type} (count : α → ℕ) (input : α × History → Dispatch) :=
  runBatch count (fun x => fill (input x) x.2)

theorem unmask_spec {n : ℕ} (U : Piece n) :
    Side U (unmask (Assembly.Discount.Cutoff.Quotient.Listing.bits U)) := by
  intro i
  simp [unmask,Assembly.Discount.Cutoff.Quotient.Listing.bits,
    List.getD_eq_getElem?_getD,i.isLt]

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.unmask_spec
