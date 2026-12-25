import CloudJointSheets
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time for final-contact lists and all static port fields -/
namespace Reservations.Paper.Cable.OldRows
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1410000
set_option maxRecDepth 10900

abbrev fieldCode := encPair Pins.detailsCode nodeCode
abbrev viewCode := encPair fullCode sheetCode

section
attribute [local irreducible] encList encPair encBits encNat encRat encUnary
attribute [local irreducible] Market.priceList Proposals.overlaps

theorem near_poly :
    ComputableInPolyTime (fun p : (Pins.Details × Cell) × Cell =>
      near p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair fieldCode nodeCode) encBool := by
  have p := fst fieldCode nodeCode
  have B := p.fst'.fst'
  have K := snd fieldCode nodeCode
  have test := Proposals.overlaps_poly.comp ((B.fst'.prod p.snd').prod K)
  have tags := p.fst'.snd'
  have bids := Market.prices_poly.comp (B.prod (tags.fst'.prod (tags.snd'.prod K)))
  exact bool_and' test (bool_not.comp ((listIsEmpty' Market.quoteCode).comp bids))

attribute [local irreducible] near
theorem survey_poly :
    ComputableInPolyTime (fun p : (Vectors × Sheet) × Cell =>
      survey p.1.1 p.1.2 p.2) (encPair viewCode nodeCode) Pins.contactCode := by
  have p := fst viewCode nodeCode
  have a := p.snd'.fst'
  have D := p.fst'.prod (a.fst'.snd'.fst'.prod (snd viewCode nodeCode))
  have c := a.snd'.fst'.snd'.snd'
  exact D.prod (filterWith near_poly (D.prod c) p.snd'.snd')

attribute [local irreducible] survey
theorem port_poly :
    ComputableInPolyTime (fun p : (Vectors × Sheet) × ℕ =>
      port p.1.1 p.1.2 p.2) (encPair viewCode encNat) Pins.portCode := by
  have p := fst viewCode encNat
  have a := p.snd'.fst'
  have j := snd viewCode encNat
  have two := a.snd'.fst'.fst'
  have u := survey_poly.comp (p.prod two.fst')
  have v := survey_poly.comp (p.prod two.snd')
  have c := a.snd'.fst'.snd'.snd'
  exact (j.prod a.fst'.fst').prod ((const false).prod
    (a.snd'.snd'.prod (c.prod (u.prod v))))
end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.port_poly
