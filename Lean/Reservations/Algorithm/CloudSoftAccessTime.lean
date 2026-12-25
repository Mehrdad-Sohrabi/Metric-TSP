import CloudSoftAccess
import CloudFlexWalkGuardTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Running time of cell reachability -/
namespace Reservations.Paper.Ribbon
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Flex.Measure
set_option maxHeartbeats 1950000
set_option maxRecDepth 8500

abbrev boardCode := encPair encUnary (encList sidesCode)
abbrev accessCode := encPair (encPair boardCode nodesCode) nodeCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair equalCity listedIn

theorem same_poly :
    ComputableInPolyTime (fun p : (ℕ × Arc) × Arc => same p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary sidesCode) sidesCode) encBool := by
  have x := fst (encPair encUnary sidesCode) sidesCode
  have y := snd (encPair encUnary sidesCode) sidesCode
  exact bool_and' (equalCity_poly.comp ((x.fst'.prod x.snd'.fst').prod y.fst'))
    (equalCity_poly.comp ((x.fst'.prod x.snd'.snd').prod y.snd'))

theorem adjacent_poly :
    ComputableInPolyTime (fun p : (ℕ × List Arc) × Arc => adjacent p.1.1 p.1.2 p.2)
      (encPair boardCode sidesCode) encBool := by
  have x := fst (encPair encUnary sidesCode) sidesCode
  have y := snd (encPair encUnary sidesCode) sidesCode
  have test := bool_or' same_poly (same_poly.comp (x.prod (y.snd'.prod y.fst')))
  have g := fst boardCode sidesCode
  exact seesWith test (g.fst'.prod (snd boardCode sidesCode)) g.snd'

attribute [local irreducible] adjacent

theorem joined_poly :
    ComputableInPolyTime (fun p : ((ℕ × List Arc) × Cells) × Cell =>
      joined p.1.1.1 p.1.1.2 p.1.2 p.2) accessCode encBool := by
  have k := fst (encPair boardCode nodesCode) nodeCode
  have u := snd (encPair boardCode nodesCode) nodeCode
  have h := listedIn_poly.comp ((k.fst'.fst'.prod k.snd').prod u)
  have r := fst (encPair boardCode nodeCode) nodeCode
  have y := snd (encPair boardCode nodeCode) nodeCode
  have z := adjacent_poly.comp (r.fst'.prod (y.prod r.snd'))
  exact bool_or' h (seesWith z (k.fst'.prod u) k.snd')

attribute [local irreducible] joined

theorem expand_poly :
    ComputableInPolyTime (fun p : (((ℕ × List Arc) × Cells) × Cell) × Cells =>
      expand p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2) (encPair accessCode nodesCode) nodesCode := by
  have vk := (fst accessCode nodesCode).fst'
  have l := snd accessCode nodesCode
  exact filterWith joined_poly (vk.fst'.prod l) vk.snd'

attribute [local irreducible] expand

theorem access_poly :
    ComputableInPolyTime (fun p : ((ℕ × List Arc) × Cells) × Cell =>
      access p.1.1.1 p.1.1.2 p.1.2 p.2) accessCode nodesCode := by
  have hK := (fst (encPair boardCode nodesCode) nodeCode).snd'
  have hn := (length_list nodeCode).comp hK
  have hi := (ComputableInPolyTime.cons nodeCode).comp
    ((snd (encPair boardCode nodesCode) nodeCode).prod (const []))
  refine iterateWithInput_of_bounded_growth
    (step:=fun p : ((ℕ × List Arc) × Cells) × Cell => expand p.1.1.1 p.1.1.2 p.1.2)
    hn hi expand_poly (growth:=fun p => (nodesCode p.1.2).length)
    ⟨hK.polyBounded_length,fun p us => ?_⟩
  unfold expand
  exact (length_encList_sublist nodeCode List.filter_sublist).trans (Nat.le_add_left _ _)

end
end Reservations.Paper.Ribbon
#print axioms Reservations.Paper.Ribbon.access_poly
