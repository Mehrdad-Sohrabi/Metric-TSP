import CloudKeepMargins
import CloudKeepPrimary
import CloudKeepMeasuresTime
import CloudKeepCreditTime
import CloudKeepEdgeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial execution of residual and deficit comparisons -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime Column
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

abbrev locationCode := encPair sidesCode (encPair nodesCode nodesCode)
abbrev locationInput := encPair rateCode locationCode
abbrev entriesCode := encPair rateCode nodesCode
abbrev hereCode := encPair entriesCode nodeCode
abbrev capCode := encPair rateCode encRat

section
attribute [local irreducible] encUnary encNat encRat encList encPair adjacent listedIn distinctCells
attribute [local irreducible] pair above link border

theorem outside_poly :
    ComputableInPolyTime (fun x : (Rate × Location) × Cell => outside x.1.1 x.1.2 x.2)
      (encPair locationInput nodeCode) encBool := by
  have v := (fst locationInput nodeCode).fst'
  have p := (fst locationInput nodeCode).snd'
  have u := snd locationInput nodeCode
  have hit := listedIn_poly.comp ((v.fst'.fst'.prod p.snd'.snd').prod u)
  have a := adjacent_poly.comp (v.prod (u.prod p.fst'.fst'))
  have b := adjacent_poly.comp (v.prod (u.prod p.fst'.snd'))
  exact bool_and' (bool_not.comp hit) (bool_or' a b)

theorem primary_poly :
    ComputableInPolyTime (fun x : Rate × Location => primary x.1 x.2) locationInput encBool :=
  (listIsEmpty' nodeCode).comp (filterWith outside_poly id'
    (snd rateCode locationCode).snd'.fst')

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.primary_poly
