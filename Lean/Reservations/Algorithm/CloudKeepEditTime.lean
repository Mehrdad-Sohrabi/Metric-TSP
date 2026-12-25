import CloudKeepEditList
import CloudKeepReserveTime
import CloudJointParityTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary running time of deterministic component pivots -/
namespace Reservations.Paper.Basis.Sections
open Flex Flex.Measure ScanPrice Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1300000
set_option maxRecDepth 9600

section
attribute [local irreducible] encNat encRat encUnary encList encPair listedIn access distinctCells
attribute [local irreducible] Cable.odd

theorem earliest_poly :
    ComputableInPolyTime (fun p : ℕ × Cell => earliest p.1 p.2) inclusionCode encUnary := by
  have n := fst encUnary nodeCode
  have mark := contains (fst nodeCode encUnary) (unary_to_binary.comp (snd nodeCode encUnary))
  exact listHeadDWithInput (filterWith mark (snd encUnary nodeCode) (range.comp n)) n

theorem blockedOwners_poly :
    ComputableInPolyTime (fun p : List Block × Rows => blockedOwners p.1 p.2)
      (encPair blockListEnc linksCode) nodesCode := by
  have pairs := flatMapWith (snd encBool blockEnc).snd'.snd'
    (const false) (fst blockListEnc linksCode)
  have us := (ComputableInPolyTime.map (fst nodeCode nodeCode)).comp pairs
  have test := odd_poly.comp ((snd linksCode nodeCode).prod (fst linksCode nodeCode))
  exact filterWith test (snd blockListEnc linksCode) us

attribute [local irreducible] earliest blockedOwners

theorem precedes_poly :
    ComputableInPolyTime (fun p : ((Rate × Cells) × Cell) × Cell =>
      precedes p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair hereCode nodeCode) encBool := by
  have p := fst hereCode nodeCode
  have n := p.fst'.fst'.fst'.fst'
  have b := snd hereCode nodeCode
  have inside := listedIn_poly.comp ((n.prod (access_poly.comp p)).prod b)
  exact bool_and' inside (unary_lt' (earliest_poly.comp (n.prod b))
    (earliest_poly.comp (n.prod p.snd')))

theorem leaders_poly :
    ComputableInPolyTime (fun p : Graph × Cells => leaders p.1.1 p.1.2 p.2)
      (encPair entriesCode nodesCode) nodesCode := by
  have x := fst (encPair entriesCode nodesCode) nodeCode
  have c := snd (encPair entriesCode nodesCode) nodeCode
  have test := bool_not.comp (seesWith precedes_poly (x.fst'.prod c) x.snd')
  have n := (fst entriesCode nodesCode).fst'.fst'.fst'
  exact distinctCells_poly.comp (n.prod (filterWith test id' (snd entriesCode nodesCode)))

theorem selectedEdits_poly :
    ComputableInPolyTime (fun p : Graph × List Block × Rows => selectedEdits p.1 p.2.1 p.2.2)
      (encPair entriesCode (encPair blockListEnc linksCode)) nodesCode :=
  leaders_poly.comp ((fst entriesCode (encPair blockListEnc linksCode)).prod
    (blockedOwners_poly.comp (snd entriesCode (encPair blockListEnc linksCode))))

end
end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.selectedEdits_poly
