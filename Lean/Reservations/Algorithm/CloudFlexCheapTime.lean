import CloudFlexCheap
import CloudKeepMeasuresTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time for the cheap-contact test -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime MetricTSP
set_option maxHeartbeats 1250000
set_option maxRecDepth 8300

section
attribute [local irreducible] encUnary encNat encRat encList encPair below edgePairs edgeEntry

theorem inexpensive_poly :
    ComputableInPolyTime (fun p : (Rate × Arc) × Edge => inexpensive p.1.1 p.1.2 p.2)
      (encPair arcCode positionCode) encBool := by
  have p := fst arcCode positionCode
  have e := snd arcCode positionCode
  have c := SmallCut.edge_poly p.fst'.fst'.fst' p.fst'.fst'.snd'.fst' e.fst' e.snd'
  have h := rat_sub' (rat_div' c p.fst'.snd') (const 1)
  exact bool_and' below_poly (rat_le' h (const 0.0045))

attribute [local irreducible] inexpensive

theorem cheapArc_poly :
    ComputableInPolyTime (fun p : Rate × Arc => cheapArc p.1 p.2)
      arcCode encBool := by
  have e := SmallCut.pairs_poly.comp (fst rateCode sidesCode).fst'.fst'
  exact bool_not.comp ((listIsEmpty' positionCode).comp (filterWith inexpensive_poly id' e))

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.cheapArc_poly
