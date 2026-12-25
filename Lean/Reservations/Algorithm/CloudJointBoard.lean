import CloudJointDistrictTime
import CloudJointDispatchTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A fixed input for bridge comparisons

An input lists the original base, the tree and early subforest in each
occupied level, the original slots in descending order, and anchors in
parity order. Each anchor carries its global rank, level and cable.
The machine builds every history-dependent table itself. -/
namespace Reservations.Paper.Cable.Board
open Market

abbrev Strip := ℕ × Flex.Tree × Rows
abbrev Wire := Face × ℕ × ℕ × Rows
abbrev Wires := List Wire
abbrev Item := (ℕ × ℕ) × (Bool × PairRow) × District
abbrev Board := Rows × List Strip × List Item × Wires

def enabled (s : History) (w : Wire) := live s w.1.1

def same (level : ℕ) (w : Wire) := decide (w.2.2.1 = level)

def place (strip : Strip) (w : Wire) : Ticket := (w.2.1,w.2.2.2,strip.2.1.2)

def band (on : Wires) (strip : Strip) : Band :=
  (strip.2.1,strip.2.2,(on.filter (same strip.1)).map (place strip))

def later (r : Item) (w : Wire) := same r.1.2 w && decide (r.1.1 < w.2.1)

def query (on : Wires) (r : Item) : District :=
  (r.2.2.1,r.2.2.2.1,r.2.2.2.2 ++ (on.filter (later r)).flatMap (·.2.2.2))

def issue (on : Wires) (r : Item) : Command :=
  (r.2.1.1,r.2.1.2,district (query on r))

def agenda (b : Board) (s : History) : Dispatch :=
  let on := b.2.2.2.filter (enabled s)
  (b.1,b.2.1.map (band on),b.2.2.1.map (issue on),b.2.2.2.map (·.1))

def run := runDispatch (fun b : Board => b.2.2.2.length)
  (fun q => agenda q.1 q.2)

end Reservations.Paper.Cable.Board
