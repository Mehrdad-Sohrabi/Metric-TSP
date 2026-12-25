import CloudFlexOriginal
import CloudFlexLinksTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Binary time for reading original masses and clearing at the root
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 450000

section
attribute [local irreducible] encUnary encBool encNat encRat encList encPair

theorem originalMass_poly :
    ComputableInPolyTime originalMass linkCode encRat := by
  have ht := (snd encBool partCode).snd'.snd'
  exact rationalSum_poly.comp (mapWith ht (const true) (snd sidesCode partsCode))

theorem clearRoot_poly :
    ComputableInPolyTime (fun p : ℕ × Link => clearRoot p.1 p.2)
      (encPair encNat linkCode) linkCode := by
  have hr := fst encNat linkCode
  have hv := snd encNat linkCode
  have ht := bool_or' (contains hv.fst'.fst' hr) (contains hv.fst'.snd' hr)
  have h0 : ComputableInPolyTime (fun _ : ℕ × Link => ([] : List Part))
      (encPair encNat linkCode) partsCode := const _
  exact ComputableInPolyTime.ite ht (hv.fst'.prod h0) hv

theorem clearRoots_poly :
    ComputableInPolyTime (fun p : ℕ × List Link => p.2.map (clearRoot p.1))
      (encPair encNat wholeLinksCode) wholeLinksCode :=
  mapWith clearRoot_poly (fst encNat wholeLinksCode) (snd encNat wholeLinksCode)
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.originalMass_poly
#print axioms Reservations.Paper.Flex.clearRoots_poly
