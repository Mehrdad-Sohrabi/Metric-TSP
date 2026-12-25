import CloudJointPort
import CloudJointAnchorTime
import CloudJointReceiptTime
import CloudJointGatherRowsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time bound for connector compilation -/
namespace Reservations.Paper.Cable.Pins
open Flex Board Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1190000
set_option maxRecDepth 9900

abbrev keyCode := encPair encNat indexCode
abbrev labelCode := encPair indexCode (encPair indexCode indexCode)
abbrev contactPairCode := encPair nodeCode (encPair contactCode contactCode)
abbrev portPartsCode := encPair encBool (encPair labelCode contactPairCode)
abbrev portCode := encPair keyCode portPartsCode
abbrev occupiedCode := encPair portCode stripCode

section
attribute [local irreducible] encBits encPair encList encRat encUnary encNat
attribute [local irreducible] cities firstCity winnerEdge marked Receipt.pairs

theorem wire_poly : ComputableInPolyTime wire portCode wireCode := by
  have key := fst keyCode portPartsCode
  have p := snd keyCode portPartsCode
  have l := p.snd'.fst'
  have contacts := p.snd'.snd'.snd'
  have u := contacts.fst'
  have v := contacts.snd'
  have links := l.fst'.prod ((winnerEdge_poly.comp v).prod l.snd')
  have sides := u.fst'.snd'.snd'.prod v.fst'.snd'.snd'
  have anchor := (winnerEdge_poly.comp u).prod p.fst'
  have i := firstCity_poly.comp u
  have j := firstCity_poly.comp v
  have b := (cons indexCode).comp ((j.prod i).prod (const []))
  have both := (cons indexCode).comp ((i.prod j).prod b)
  have row := key.fst'.prod (links.prod sides)
  exact (row.prod anchor).prod (key.snd'.fst'.prod (key.snd'.snd'.prod both))

theorem card_poly : ComputableInPolyTime card portCode Receipt.cardCode := by
  have key := fst keyCode portPartsCode
  have p := (snd keyCode portPartsCode).snd'
  have e := p.fst'.fst'
  have c := p.snd'.fst'
  have U := p.snd'.snd'.fst'
  have V := p.snd'.snd'.snd'
  have u := U.fst'.snd'.snd'
  have v := V.fst'.snd'.snd'
  have a := (winnerEdge_poly.comp U).prod (u.prod (marked_poly.comp U))
  have b := (winnerEdge_poly.comp V).prod (v.prod (marked_poly.comp V))
  have cu := Receipt.pairs_poly.comp (u.prod ((listAppend encNat).comp (v.prod c)))
  have cv := Receipt.pairs_poly.comp (v.prod ((listAppend encNat).comp (u.prod c)))
  have l := e.prod (u.prod cu)
  have r := e.prod (v.prod cv)
  exact (key.fst'.prod (a.prod (l.prod r))).prod b

attribute [local irreducible] wire

theorem station_poly :
    ComputableInPolyTime station occupiedCode PathBoard.stationCode := by
  have p := fst portCode stripCode
  have q := p.snd'.fst'
  have u := p.snd'.snd'.snd'.snd'.fst'
  have v := p.snd'.snd'.snd'.snd'.snd'
  have l := (flatten encNat).comp u.snd'
  have r := (flatten encNat).comp v.snd'
  have a := ite' q r l
  have either := (listAppend encNat).comp (l.prod r)
  have b := ite' q (cities_poly.comp u) (cities_poly.comp v)
  exact (wire_poly.comp p).prod ((snd portCode stripCode).prod (a.prod (either.prod b)))
end
end Reservations.Paper.Cable.Pins
#print axioms Reservations.Paper.Cable.Pins.wire_poly
#print axioms Reservations.Paper.Cable.Pins.card_poly
#print axioms Reservations.Paper.Cable.Pins.station_poly
