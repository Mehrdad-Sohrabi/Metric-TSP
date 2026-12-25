import CloudWallProgramInput
import CloudWallPortfolioTime
import CloudJointSheetsTable
import CloudFlexStaticOrdered
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Specialization to the ordered reservation program -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff Flex Flex.Measure
open Cable Cable.OldRows Manuscript.Sparse.Shore
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1850000
set_option maxRecDepth 10900


section
attribute [local irreducible] encPair encList encRat encNat encUnary encBool prices positiveIds
attribute [local irreducible] OldRows.sequence arranged Cable.mirror

theorem prepare_poly :
    ComputableInPolyTime prepare OldRows.programCode portfolioCode := by
  have p := id' (encIn:=OldRows.programCode)
  have t := p.fst'.fst'.prod (Cable.MarkerBuild.mirror_poly.comp p.fst'.snd')
  exact t.prod ((OldRows.sequence_poly.comp p.snd').prod (arranged_poly.comp p.snd'))

theorem quoted_poly : ComputableInPolyTime quoted OldRows.programCode SmallCut.ratListEnc :=
  prices_poly.comp prepare_poly

theorem funded_poly : ComputableInPolyTime funded OldRows.programCode nodeCode :=
  positiveIds_poly.comp prepare_poly
end

end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.quoted_poly
