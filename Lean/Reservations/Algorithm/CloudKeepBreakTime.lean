import CloudKeepBreak
import CloudKeepDrawOpenedTime
import CloudKeepReserveTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time for the combined regional output -/
namespace Reservations.Paper.Basis.Sections
open ScanPrice Flex Flex.Measure Cable Attach Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 240000
set_option maxRecDepth 10000

abbrev entryEnc := encPair (encPair tenderCode openedEnc) blockListEnc

section
attribute [local irreducible] encNat encRat encUnary encList encPair history ScanPrice.lower publish divide
attribute [local irreducible] recover locations Proposals.Site.uniqueRecords

theorem issue_poly :
    ComputableInPolyTime (fun p : Desk × Cluster => issue p.1 p.2)
      (encPair deskCode clusterCode) entryEnc := by
  unfold issue
  have z := fst deskCode clusterCode
  have b := snd deskCode clusterCode
  have h := history_poly.comp (z.fst'.prod b)
  have output := (h.prod z.snd'.fst').prod publish_poly
  exact output.prod (divide_poly.comp (h.prod publish_poly.fst'.snd'))

attribute [local irreducible] issue

theorem dispatch_poly :
    ComputableInPolyTime (fun p : Journal × Sides => dispatch p.1 p.2) runCode (encList entryEnc) := by
  unfold dispatch
  have j := fst replayCode rowsOfSides
  have h := j.fst'
  have g := recover_poly.comp j
  have b := Proposals.Site.uniqueRecords_poly.comp (h.fst'.fst'.prod h.snd'.snd')
  have z := (h.fst'.prod h.snd'.fst').prod (locations_poly.comp g)
  have ledger := mapWith ScanPrice.lower_poly z b
  exact mapWith issue_poly (z.prod (ledger.prod (snd replayCode rowsOfSides))) b

end
end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.dispatch_poly
