import CloudJointAnchor
import CloudJointGatherRows
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Compiling a connector directly from member and contact records -/
namespace Reservations.Paper.Cable.Pins
open Flex

abbrev Key := ℕ × ℕ × ℕ
abbrev PortLabels := Index × Index × Index
abbrev Port := Key × Bool × PortLabels × City × Contact × Contact
abbrev Occupied := Port × Board.Strip

def lhs (p : Port) : Contact := p.2.2.2.2.1
def rhs (p : Port) : Contact := p.2.2.2.2.2

def wire (p : Port) : Board.Wire :=
  let U := lhs p
  let V := rhs p
  let l := p.2.2.1
  let row : Entry := (p.1.1,(l.1,winnerEdge V,l.2),U.1.2.2,V.1.2.2)
  let i := firstCity U
  let j := firstCity V
  ((row,winnerEdge U,p.2.1),p.1.2.1,p.1.2.2,[(i,j),(j,i)])

def card (p : Port) : Receipt.Card :=
  let U := lhs p
  let V := rhs p
  let u := U.1.2.2
  let v := V.1.2.2
  let c := p.2.2.2.1
  let e := p.2.2.1.1
  let onL := (winnerEdge U,u,marked U)
  let onR := (winnerEdge V,v,marked V)
  let offL := (e,u,Receipt.pairs u (v ++ c))
  let offR := (e,v,Receipt.pairs v (u ++ c))
  ((p.1.1,onL,offL,offR),onR)

def station (p : Occupied) : PathBoard.Station :=
  let U := lhs p.1
  let V := rhs p.1
  let l := U.2.flatten
  let r := V.2.flatten
  let primary := if p.1.2.1 then r else l
  let other := if p.1.2.1 then cities U else cities V
  (wire p.1,p.2,primary,l ++ r,other)

end Reservations.Paper.Cable.Pins
