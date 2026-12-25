import CloudFlexYSide
import CloudFlexYFreeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for supplemental side contact selection -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime Column
set_option maxHeartbeats 2100000
set_option maxRecDepth 9400

abbrev sideLimit := encPair evaluationCode encRat

section
attribute [local irreducible] encNat encRat encUnary encList encPair link member shareTest

theorem underCap_poly :
    ComputableInPolyTime (fun p : (Evaluation × ℚ) × Cell => underCap p.1.1 p.1.2 p.2)
      (encPair sideLimit nodeCode) encBool := by
  have h := fst (encPair sideLimit nodeCode) nodeCode
  have v := snd (encPair sideLimit nodeCode) nodeCode
  have m := link_poly.comp (h.fst'.fst'.fst'.prod (h.snd'.prod v))
  have test := rat_lt' h.fst'.snd' (minPoly (const 1) m)
  have f := (fst sideLimit nodeCode).fst'.snd'.snd'.snd'
  exact bool_not.comp (seesWith test id' f)

attribute [local irreducible] underCap

theorem meetsCap_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cell) × Cell => meetsCap p.1.1 p.1.2 p.2)
      (encPair targetCode nodeCode) encBool := by
  have a := fst targetCode nodeCode
  have g := a.fst'
  have m := link_poly.comp (g.fst'.prod (a.snd'.prod (snd targetCode nodeCode)))
  have e := g.snd'.fst'.fst'
  have u := underCap_poly.comp ((g.prod m).prod e.fst')
  have v := underCap_poly.comp ((g.prod m).prod e.snd')
  exact bool_and' (rat_lt' (const 0) m) (bool_and' u v)

attribute [local irreducible] meetsCap

theorem leading_poly :
    ComputableInPolyTime (fun p : Evaluation × Bool => leading p.1 p.2)
      sideEvalCode encBool := by
  have g := fst evaluationCode encBool
  exact seesWith meetsCap_poly (g.prod member_poly) g.snd'.snd'.snd'

attribute [local irreducible] leading

theorem sideSign_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Bool => sideSign p.1.1 p.1.2 p.2)
      endArg encBool := by
  have p := fst sourceTestCode encBool
  have b := snd sourceTestCode encBool
  have lead := leading_poly.comp (p.fst'.prod b)
  have left := leading_poly.comp (p.fst'.prod (const false))
  exact bool_and' (shareTest_poly.comp p) (bool_and' lead (bool_not.comp (bool_and' b left)))

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.sideSign_poly

