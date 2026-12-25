import CloudWallSelectors
import CloudWallProgramInputTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial classification in one ordered reservation program -/
namespace Reservations.Paper.Due
open Turing Turing.MultiTapeTM ComputableInPolyTime
open Flex Flex.Measure Cable Cable.OldRows
set_option maxHeartbeats 2250000
set_option maxRecDepth 11000

abbrev contactsCode := encPair Pins.contactCode Pins.contactCode

section
attribute [local irreducible] encPair encList encRat encNat encUnary encBool rowAt
attribute [local irreducible] Pins.cities Pins.survived survey OldRows.lower PathBoard.span equalCity

theorem contacts_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => contacts p.1 p.2)
      siteCode contactsCode := by
  have p := fst portfolioCode sampleCode
  have s := snd portfolioCode sampleCode
  have sheet := s.prod rowAt_poly.fst'.snd'.snd'.snd'
  have t := p.fst'.fst'.prod sheet
  have a := s.snd'.fst'.fst'
  exact (survey_poly.comp (t.prod a.fst')).prod (survey_poly.comp (t.prod a.snd'))

theorem poles_poly : ComputableInPolyTime poles contactsCode sidesCode :=
  (Pins.cities_poly.comp (fst Pins.contactCode Pins.contactCode)).prod
    (Pins.cities_poly.comp (snd Pins.contactCode Pins.contactCode))

theorem highPrefix_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => highPrefix p.1 p.2)
      siteCode linksCode := by
  have p := fst portfolioCode sampleCode
  have s := snd portfolioCode sampleCode
  exact lower_poly.comp (((p.fst'.fst'.prod p.snd'.fst').prod s).prod s.fst'.snd'.fst')

attribute [local irreducible] contacts poles highPrefix

theorem adjacent_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => adjacent p.1 p.2)
      siteCode encBool := by
  have n := (fst portfolioCode sampleCode).fst'.fst'.fst'
  have m := n.prod highPrefix_poly
  have b := poles_poly.comp contacts_poly
  have x := PathBoard.span_poly.comp (m.prod b.fst')
  have y := PathBoard.span_poly.comp (m.prod b.snd')
  exact equalCity_poly.comp ((n.prod x).prod y)

theorem thirdCell_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => thirdCell p.1 p.2)
      siteCode encBool := by
  have xs := (listAppend nodeCode).comp (contacts_poly.fst'.snd'.prod contacts_poly.snd'.snd')
  exact unusual_poly.comp ((rowAt_poly.fst'.prod (poles_poly.comp contacts_poly)).prod xs)

theorem keptAll_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => keptAll p.1 p.2)
      siteCode encBool := by
  have c := (snd portfolioCode sampleCode).snd'.fst'.snd'.snd'
  exact bool_and' (Pins.survived_poly.comp (contacts_poly.fst'.prod c))
    (Pins.survived_poly.comp (contacts_poly.snd'.prod c))

attribute [local irreducible] Due.adjacent thirdCell keptAll loose

theorem marker_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => marker p.1 p.2)
      siteCode encBool := bool_and' loose_poly adjacent_poly

theorem regular_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => regular p.1 p.2)
      siteCode encBool :=
  bool_and' loose_poly (bool_and' (bool_not.comp adjacent_poly) (bool_not.comp thirdCell_poly))

theorem bridge_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => bridge p.1 p.2)
      siteCode encBool := bool_and' regular_poly (bool_not.comp keptAll_poly)

theorem spine_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => spine p.1 p.2)
      siteCode encBool := bool_and' regular_poly keptAll_poly

theorem markerIds_poly :
    ComputableInPolyTime markerIds OldRows.programCode nodeCode :=
  (pickIds_poly marker marker_poly).comp prepare_poly

theorem regularIds_poly :
    ComputableInPolyTime regularIds OldRows.programCode nodeCode :=
  (pickIds_poly regular regular_poly).comp prepare_poly

theorem bridgeIds_poly :
    ComputableInPolyTime bridgeIds OldRows.programCode nodeCode :=
  (pickIds_poly bridge bridge_poly).comp prepare_poly

theorem spineIds_poly :
    ComputableInPolyTime spineIds OldRows.programCode nodeCode :=
  (pickIds_poly spine spine_poly).comp prepare_poly

end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.markerIds_poly
#print axioms Reservations.Paper.Due.bridgeIds_poly
#print axioms Reservations.Paper.Due.spineIds_poly
