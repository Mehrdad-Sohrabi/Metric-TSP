import CloudExteriorPrepare
import CloudExteriorEligibleTime
import CloudExteriorSingleTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.Flex.Measure
  Paper.SmallCut Paper.Proposals.Site
set_option maxHeartbeats 1650000
set_option maxRecDepth 8500

abbrev rawCode := encPair inputEnc (encPair (encList encRat)
  (encPair nodesCode (encList clusterCode)))
abbrev Raw := Input × List ℚ × Cells × List Cluster

def ready (p : Raw) := prepare p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2

attribute [local irreducible] encNat encRat encUnary encList encPair encBool
  recordAt allNodes distinctCells tested
theorem buildLine_time :
    ComputableInPolyTime (fun p : (Vectors × Cells × List Cluster) × Cell =>
      buildLine p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair archiveCode nodeCode) lineEnc := by
  have b := fst archiveCode nodeCode
  have v := b.fst'
  have U := snd archiveCode nodeCode
  have r := recordAt_poly.comp ((v.fst'.prod b.snd'.snd').prod U)
  have h := tested_time (v.prod r.fst') b.snd'.fst' U r.snd'.snd'
  exact r.fst'.prod (U.prod (distinctCells_poly.comp (v.fst'.prod h)))

attribute [local irreducible] buildLine
theorem buildLines_time :
    ComputableInPolyTime (fun p : Vectors × Cells × List Cluster => buildLines p.1 p.2.1 p.2.2)
      archiveCode (encList lineEnc) := by
  have b := id' (encIn:=archiveCode)
  have n := b.fst'.fst'
  have list := allNodes_poly.comp (n.prod b.snd'.snd')
  exact mapWith buildLine_time b (distinctCells_poly.comp (n.prod list))

attribute [local irreducible] buildLines
theorem ready_time : ComputableInPolyTime ready rawCode singleEnc := by
  have p := id' (encIn:=rawCode)
  have v := (unary_add' p.fst'.fst' (const 1)).prod (p.snd'.fst'.prod p.fst'.snd')
  exact p.fst'.prod (p.snd'.fst'.prod (buildLines_time.comp (v.prod p.snd'.snd')))

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.ready_time
