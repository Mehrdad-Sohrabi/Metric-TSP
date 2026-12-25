import CloudJointCrossing
import CloudJointPort
import CloudJointTariff
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Compiling a marker program and menu from the same input

Each event carries a pair of contact surveys, an original displaced
edge and its band rank. A shared list gives every ordinary pair and
its band rank before exchange. All crossing decisions use the same
pre-exchange graph. -/
namespace Reservations.Paper.Cable.MarkerBuild
open Flex Pins

abbrev Event := Port × Index × ℕ
abbrev Past := ℕ × Index × Index
abbrev Rest := Receipt.Ticket × PairRow
abbrev Context := Vectors × Rows × List Past × List Event
abbrev Setup := Context × List Rest

def frame (C : Context) (e : Event) : Rows :=
  let pri := C.2.2.2.filter fun p => decide (p.1.1.2.1 < e.1.1.2.1)
  let old := C.2.2.1.filter fun p => decide (p.1 < e.2.2)
  C.2.1 ++ pri.map (·.2.1) ++ old.map (·.2.1) ++ old.map (·.2.2) ++
    [e.1.2.2.1.1] ++ [winnerEdge (rhs e.1)]

def rotated (C : Context) (e : Event) :=
  !(Crossing.check C.1.1 (frame C e) (winnerEdge (lhs e.1)) e.2.1 (marked (lhs e.1)))

def entry (C : Context) (e : Event) : MarkerPass.Record :=
  let q := (wire e.1).1
  let both := q.1.2.2
  let switched := ((turn q).1,(turn q).2.1,both.swap)
  (if rotated C e then switched else q.1,e.2.1)

def site (C : Context) (e : Event) : ChoicesAt.Special :=
  let r := card e.1
  if rotated C e then (r.1.1,r.2,r.1.2.2.2,r.1.2.2.1) else r.1

def ordinary (q : Market.Quotes) (r : Rest) : ChoicesAt.Normal :=
  let a := r.2.2.1
  let b := r.2.2.2
  let alt := r.1.2.1
  let sides := (r.2.1,Receipt.pairs r.2.1 r.1.2.2)
  (r.1.1,a,(Receipt.lowPrice q b alt,sides),(Receipt.lowPrice q a alt,sides))

def program (p : Setup) : MarkerPass.Program :=
  ((p.1.2.1,p.2.map Prod.snd),p.1.2.2.2.map (entry p.1))

def menu (p : Setup) : ChoicesAt.Menu :=
  (p.1.2.2.2.map (site p.1),p.2.reverse.map (ordinary (Receipt.tariff p.1.1)))

end Reservations.Paper.Cable.MarkerBuild
