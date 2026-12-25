import CloudKeepDrawOpened
import CloudKeepDrawTime
import CloudKeepOpenTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time for the combined regional output -/
namespace Reservations.Paper.Basis.ScanPrice
open Flex Flex.Measure Cable Attach Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

abbrev openedEnc := encPair reportEnc Pairs.ticketsCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair history emit
attribute [local irreducible] ordinary distinctCells recover locations Proposals.Site.uniqueRecords
attribute [local irreducible] produce Pairs.prepare lower

theorem publish_poly :
    ComputableInPolyTime (fun p : Desk × Cluster => publish p.1 p.2)
      (encPair deskCode clusterCode) openedEnc := by
  have z := fst deskCode clusterCode
  have b := snd deskCode clusterCode
  have h := history_poly.comp (z.fst'.prod b)
  have v := (z.fst'.fst'.fst'.prod b.fst').prod z.snd'.fst'
  have w := (length_list nodeCode).comp b.snd'.snd'
  exact produce_poly.prod (Pairs.prepare_poly.comp (v.prod (w.prod h.snd')))

attribute [local irreducible] publish

theorem drawOpened_poly :
    ComputableInPolyTime (fun p : Journal × Sides => drawOpened p.1 p.2) runCode (encList openedEnc) := by
  have j := fst replayCode rowsOfSides
  have h := j.fst'
  have g := recover_poly.comp j
  have b := Proposals.Site.uniqueRecords_poly.comp (h.fst'.fst'.prod h.snd'.snd')
  have z := (h.fst'.prod h.snd'.fst').prod (locations_poly.comp g)
  have ledger := mapWith lower_poly z b
  exact mapWith publish_poly (z.prod (ledger.prod (snd replayCode rowsOfSides))) b

end
end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.drawOpened_poly
