import CloudFlexZIdentify
import CloudFlexYSignsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial execution of site normalization and activation -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2300000
set_option maxRecDepth 9500

abbrev summariesCode := encList evaluationCode
abbrev samplesCode := encPair encUnary summariesCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair activeAt locations equalCity signList

theorem sameSite_poly :
    ComputableInPolyTime (fun p : (ℕ × Cell) × Evaluation => sameSite p.1.1 p.1.2 p.2)
      (encPair inclusionCode evaluationCode) encBool :=
  equalCity_poly.comp ((fst inclusionCode evaluationCode).prod
    (snd inclusionCode evaluationCode).snd'.fst'.fst'.fst')

theorem sampleAt_poly :
    ComputableInPolyTime (fun p : (ℕ × List Evaluation) × Cell => sampleAt p.1.1 p.1.2 p.2)
      (encPair samplesCode nodeCode) evaluationCode := by
  have z := fst samplesCode nodeCode
  have hits := filterWith sameSite_poly (z.fst'.prod (snd samplesCode nodeCode)) z.snd'
  exact listHeadDWithInput hits (const default)

theorem signedAt_poly :
    ComputableInPolyTime (fun p : List Location × Evaluation => signedAt p.1 p.2)
      activeCode siteEntryCode := by
  have h := (snd logCode evaluationCode).prod activeAt_poly
  exact h.prod (signList_poly.comp ((fst logCode evaluationCode).prod h))

attribute [local irreducible] signedAt sampleAt

theorem entries_poly :
    ComputableInPolyTime (fun p : ℕ × List Evaluation => entries p.1 p.2)
      samplesCode (encList siteEntryCode) := by
  have z := fst samplesCode evaluationCode
  have g := snd samplesCode evaluationCode
  have e := sampleAt_poly.comp (z.prod g.snd'.fst'.fst'.fst')
  have m := signedAt_poly.comp ((locations_poly.comp z.snd').prod e)
  exact mapWith m id' (snd encUnary summariesCode)

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.entries_poly

