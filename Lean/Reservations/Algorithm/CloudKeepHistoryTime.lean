import CloudKeepHistory
import CloudKeepIdentifyTime
import CloudKeepGenerateTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Recover the parent by scanning the hierarchy once for every history row.
Both residual lists are filters of lists supplied by the history or parent. -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 750000
set_option maxRecDepth 7900

abbrev loggedCode := encPair encRat (encPair nodesCode (encPair sidesCode nodesCode))
abbrev archiveCode := encPair fullCode (encPair nodesCode (encList clusterCode))
abbrev replayCode := encPair archiveCode (encList loggedCode)

section
attribute [local irreducible] encUnary encNat encRat encList encPair listedIn identifies

theorem omitListed_poly :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Cell => omitListed p.1.1 p.1.2 p.2)
      (encPair bookCode nodeCode) encBool := bool_not.comp listedIn_poly

theorem recoverParent_poly :
    ComputableInPolyTime (fun p : (ℕ × List Cluster) × Cell => recoverParent p.1.1 p.1.2 p.2)
      (encPair libraryCode nodeCode) clusterCode := by
  have a := fst libraryCode nodeCode
  have e := snd libraryCode nodeCode
  have hits := filterWith identifies_poly (a.fst'.prod e) a.snd'
  exact listHeadDWithInput hits (const ((0,[],[]) : Cluster))

attribute [local irreducible] omitListed recoverParent

theorem readEvent_poly :
    ComputableInPolyTime (fun p : Archive × Logged => readEvent p.1 p.2)
      (encPair archiveCode loggedCode) evaluationCode := by
  have z := fst archiveCode loggedCode
  have a := snd archiveCode loggedCode
  have n := z.fst'.fst'
  have e := a.snd'.snd'.fst'
  have b := recoverParent_poly.comp ((n.prod z.snd'.snd').prod e.fst')
  have t := (cons nodeCode).comp (e.snd'.prod (const []))
  have ends := (cons nodeCode).comp (e.fst'.prod t)
  have rest := filterWith omitListed_poly (n.prod ends) a.snd'.fst'
  have final := filterWith omitListed_poly (n.prod z.snd'.fst') b.snd'.snd'
  have location := e.prod (rest.prod a.snd'.snd'.snd')
  exact (z.fst'.prod b.fst').prod (location.prod (b.snd'.snd'.prod final))

theorem recover_poly :
    ComputableInPolyTime (fun p : Archive × List Logged => recover p.1 p.2)
      replayCode (encList evaluationCode) :=
  mapWith readEvent_poly (fst archiveCode (encList loggedCode))
    (snd archiveCode (encList loggedCode))

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.recover_poly
