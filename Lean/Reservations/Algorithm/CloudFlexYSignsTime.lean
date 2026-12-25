import CloudFlexYSigns
import CloudFlexYSideTime
import CloudFlexYSpreadTime
import CloudFlexXPointTime
import CloudFlexXFarTime
import CloudFlexDispatchTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial bounds for the seven activation decisions -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime Column
set_option maxHeartbeats 2000000
set_option maxRecDepth 9400

section
attribute [local irreducible] encNat encRat encUnary encList encPair member
attribute [local irreducible] ordinarySign sideSign vacantTest dormantSign witnessSign farSign

theorem indicatorQ_poly : ComputableInPolyTime indicatorQ encBool encRat :=
  ComputableInPolyTime.ite id' (const 1) (const 0)

theorem extraSign_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Bool => extraSign p.1.1 p.1.2 p.2)
      endArg encBool := by
  have dormant := dormantSign_poly.comp (fst sourceTestCode encBool)
  exact bool_or' vacantTest_poly (bool_and' (bool_not.comp dormant) sideSign_poly)

attribute [local irreducible] indicatorQ extraSign

theorem signPair_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Bool => signPair p.1.1 p.1.2 p.2)
      endArg ratesCode := by
  have h := fst sourceTestCode encBool
  have u := member_poly.comp (h.fst'.prod (snd sourceTestCode encBool))
  have pos := ordinarySign_poly.comp (h.prod u)
  exact (indicatorQ_poly.comp pos).prod (indicatorQ_poly.comp extraSign_poly)

attribute [local irreducible] signPair

theorem signList_poly :
    ComputableInPolyTime (fun p : List Location × Evaluation × Cells =>
      signList p.1 p.2.1 p.2.2) witnessArg feesCode := by
  have h := snd logCode sourceTestCode
  have u := signPair_poly.comp (h.prod (const false))
  have v := signPair_poly.comp (h.prod (const true))
  have w := indicatorQ_poly.comp witnessSign_poly
  have a := indicatorQ_poly.comp (farSign_poly.comp h)
  exact (u.prod v).prod (w.prod (a.prod (dormantSign_poly.comp h)))

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.signList_poly

