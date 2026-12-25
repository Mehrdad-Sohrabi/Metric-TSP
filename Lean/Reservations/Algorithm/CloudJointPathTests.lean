import CloudJointBoard
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Testing a history-dependent path from static records

A probe holds one cable and its anchor labels, the vertex count in
unary, its earlier forest, the fixed primary path and the vertices of
the opposite anchors. The only changing arcs are earlier live cables.
The test searches for a path to either endpoint of any primary edge. -/
namespace Reservations.Paper.Cable.PathBoard
open Board

abbrev Probe := Wire × ℕ × Rows × Rows × City
abbrev Probes := List Probe
abbrev Plan := Rows × List Strip × List Item × Probes

def priorWire (w u : Wire) := same w.2.2.1 u && decide (u.2.1 < w.2.1)

def beforeLinks (on : Wires) (p : Probe) : Rows :=
  p.2.2.1 ++ (on.filter (priorWire p.1)).flatMap (·.2.2.2)

def search (n : ℕ) (g : Rows) (y : ℕ) : City :=
  Flex.layer (Market.vertices n,g) (y,y) y n

def endpoint (n : ℕ) (path : Rows) (w : ℕ) : Bool :=
  !((List.range n).filter fun u => path.contains (w,u)).isEmpty

def reaches (n : ℕ) (g path : Rows) (y : ℕ) : Bool :=
  let found := search n g y
  !((List.range n).filter fun w => found.contains w && endpoint n path w).isEmpty

def test (on : Wires) (p : Probe) : Bool :=
  let g := beforeLinks on p
  !((List.range p.2.1).filter fun y =>
    p.2.2.2.2.contains y && reaches p.2.1 g p.2.2.2.1 y).isEmpty

def need (on : Wires) (p : Probe) : Rows :=
  if test on p then p.2.2.1 else p.2.2.1 ++ p.2.2.2.1

def ticket (on : Wires) (p : Probe) : Ticket :=
  (p.1.2.1,p.1.2.2.2,need on p)

def choice (on : Wires) (p : Probe) : Face :=
  let r := p.1.1
  (r.1,r.2.1,if test on p then !r.2.2 else r.2.2)

def panel (on : Wires) (active : Probes) (r : Strip) : Band :=
  (r.2.1,r.2.2,(active.filter fun p => same r.1 p.1).map (ticket on))

def dispatch (b : Plan) (s : History) : Dispatch :=
  let all := b.2.2.2
  let on := (all.map Prod.fst).filter (Board.enabled s)
  let selected := all.filter (fun p => Board.enabled s p.1)
  (b.1,b.2.1.map (panel on selected),b.2.2.1.map (issue on),all.map (choice on))

def run := runDispatch (fun b : Plan => b.2.2.2.length) (fun q => dispatch q.1 q.2)

end Reservations.Paper.Cable.PathBoard
