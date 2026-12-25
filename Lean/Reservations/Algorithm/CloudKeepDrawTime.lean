import CloudKeepDraw
import CloudKeepMarketTime
import CloudFlexBOptimizeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial bit complexity of all regional searches together -/
namespace Reservations.Paper.Basis.ScanPrice
open Flex Flex.Measure Cable Attach Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

abbrev reportEnc := encPair clusterCode (encList rowEnc)
abbrev deskCode := encPair envCode (encPair ledgerCode rowsOfSides)
abbrev runCode := encPair replayCode rowsOfSides

section
attribute [local irreducible] encNat encRat encUnary encList encPair history emit
attribute [local irreducible] ordinary distinctCells recover locations Proposals.Site.uniqueRecords

theorem extractLower_poly : ComputableInPolyTime extractLower historyCode oneCode := by
  have h := id' (encIn:=historyCode)
  have items := filterWith ordinary_poly h h.fst'.snd'
  exact h.fst'.fst'.snd'.prod (distinctCells_poly.comp (h.fst'.fst'.fst'.fst'.prod items))

theorem lower_poly :
    ComputableInPolyTime (fun p : Environment × Cluster => lower p.1 p.2)
      (encPair envCode clusterCode) oneCode :=
  extractLower_poly.comp history_poly

theorem produce_poly :
    ComputableInPolyTime (fun p : Desk × Cluster => produce p.1 p.2)
      (encPair deskCode clusterCode) reportEnc := by
  have z := fst deskCode clusterCode
  have b := snd deskCode clusterCode
  have h := history_poly.comp (z.fst'.prod b)
  exact b.prod (emit_poly.comp ((h.prod z.snd'.fst').prod z.snd'.snd'))

attribute [local irreducible] lower produce

theorem draw_poly :
    ComputableInPolyTime (fun p : Journal × Sides => draw p.1 p.2) runCode (encList reportEnc) := by
  have j := fst replayCode rowsOfSides
  have h := j.fst'
  have g := recover_poly.comp j
  have b := Proposals.Site.uniqueRecords_poly.comp (h.fst'.fst'.prod h.snd'.snd')
  have z := (h.fst'.prod h.snd'.fst').prod (locations_poly.comp g)
  have ledger := mapWith lower_poly z b
  exact mapWith produce_poly (z.prod (ledger.prod (snd replayCode rowsOfSides))) b

end
end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.draw_poly
