import CloudJointPortTime
import CloudJointTariff
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Static batch preparation from lists of contacts, strips and ordinary data

A bridge uses one strip per site. A spine also uses the original
tree to prepare the path queries. The two branches share the same
data format, and neither branch requires the chosen anchor or a
secondary purchase in its input. -/
namespace Reservations.Paper.Cable.Pins
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1200000
set_option maxRecDepth 9700

abbrev Setup := Vectors × Rows × List Board.Item × List Receipt.Ticket
abbrev Bundle := Setup × Rows × List Occupied

def board (p : Bundle) : Board.Board :=
  (p.1.2.1,p.2.2.map Prod.snd,p.1.2.2.1,p.2.2.map fun z => wire z.1)

def roster (p : Bundle) : PathBoard.Roster :=
  (p.2.1,p.1.2.1,p.1.2.2.1,p.2.2.map station)

def stock (p : Bundle) : Receipt.Stock :=
  (Receipt.tariff p.1.1,p.2.2.map (fun z => card z.1),p.1.2.2.2)

abbrev slotsCode := encPair (encList Board.itemCode) (encList Receipt.ticketCode)
abbrev setupCode := encPair fullCode (encPair linksCode slotsCode)
abbrev inputsCode := encPair linksCode (encList occupiedCode)
abbrev bundleCode := encPair setupCode inputsCode

section
attribute [local irreducible] encPair encList encRat encNat encUnary wire station card Receipt.tariff

theorem board_poly : ComputableInPolyTime board bundleCode Board.boardCode := by
  have a := fst setupCode inputsCode
  have b := snd setupCode inputsCode
  have rows := (ComputableInPolyTime.map (snd portCode Board.stripCode)).comp b.snd'
  have ws := (ComputableInPolyTime.map (wire_poly.comp (fst portCode Board.stripCode))).comp b.snd'
  exact a.snd'.fst'.prod (rows.prod (a.snd'.snd'.fst'.prod ws))

theorem roster_poly : ComputableInPolyTime roster bundleCode PathBoard.rosterCode := by
  have a := fst setupCode inputsCode
  have b := snd setupCode inputsCode
  have vs := (ComputableInPolyTime.map station_poly).comp b.snd'
  exact b.fst'.prod (a.snd'.fst'.prod (a.snd'.snd'.fst'.prod vs))

theorem stock_poly : ComputableInPolyTime stock bundleCode Receipt.stockCode := by
  have a := fst setupCode inputsCode
  have b := snd setupCode inputsCode
  have cs := (ComputableInPolyTime.map (card_poly.comp (fst portCode Board.stripCode))).comp b.snd'
  exact (Receipt.tariff_poly.comp a.fst').prod (cs.prod a.snd'.snd'.snd')
end

end Reservations.Paper.Cable.Pins
#print axioms Reservations.Paper.Cable.Pins.board_poly
#print axioms Reservations.Paper.Cable.Pins.roster_poly
#print axioms Reservations.Paper.Cable.Pins.stock_poly
