import CloudJointBoard
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial running time from one static bridge input -/
namespace Reservations.Paper.Cable.Board
open Flex Market Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2300000
set_option maxRecDepth 9800
abbrev forestCode := encPair treeCode linksCode
abbrev stripCode := encPair encNat forestCode
abbrev infoCode := encPair encNat (encPair encNat linksCode)
abbrev wireCode := encPair faceCode infoCode
abbrev wiresCode := encList wireCode
abbrev supplementCode := encPair (encPair encBool pairRowCode) districtCode
abbrev itemCode := encPair indexCode supplementCode
abbrev registerCode := encPair (encList itemCode) wiresCode
abbrev partsCode := encPair (encList stripCode) registerCode
abbrev boardCode := encPair linksCode partsCode
abbrev lineCode := encPair wiresCode itemCode
abbrev stripQueryCode := encPair wiresCode stripCode

section
attribute [local irreducible] encPair encNat encList encRat encUnary

theorem enabled_poly :
    ComputableInPolyTime (fun q : History × Wire => enabled q.1 q.2)
      (encPair historyCode wireCode) encBool :=
  live_poly.comp ((fst historyCode wireCode).prod (snd historyCode wireCode).fst'.fst')

theorem same_poly :
    ComputableInPolyTime (fun q : ℕ × Wire => same q.1 q.2)
      (encPair encNat wireCode) encBool :=
  decide_eq' (snd encNat wireCode).snd'.snd'.fst' (fst encNat wireCode)

theorem place_poly :
    ComputableInPolyTime (fun q : Strip × Wire => place q.1 q.2)
      (encPair stripCode wireCode) ticketCode := by
  have r := (snd stripCode wireCode).snd'
  have f := (fst stripCode wireCode).snd'.fst'.snd'
  exact r.fst'.prod (r.snd'.snd'.prod f)

theorem band_poly :
    ComputableInPolyTime (fun q : Wires × Strip => band q.1 q.2) stripQueryCode bandCode := by
  have strip := snd wiresCode stripCode
  have rows := filterWith same_poly strip.fst' (fst wiresCode stripCode)
  exact strip.snd'.fst'.prod (strip.snd'.snd'.prod (mapWith place_poly strip rows))

theorem later_poly :
    ComputableInPolyTime (fun q : Item × Wire => later q.1 q.2)
      (encPair itemCode wireCode) encBool := by
  have i := (fst itemCode wireCode).fst'
  have w := snd itemCode wireCode
  exact bool_and' (same_poly.comp (i.snd'.prod w)) (binary_lt' i.fst' w.snd'.fst')

attribute [local irreducible] enabled place same band later

theorem query_poly :
    ComputableInPolyTime (fun q : Wires × Item => query q.1 q.2) lineCode districtCode := by
  have i := snd wiresCode itemCode
  have d := i.snd'.snd'
  have rows := filterWith later_poly i (fst wiresCode itemCode)
  have lists := (ComputableInPolyTime.map (snd faceCode infoCode).snd'.snd').comp rows
  have cables := (flatten indexCode).comp lists
  have prefixLinks := (listAppend indexCode).comp (d.snd'.snd'.prod cables)
  exact d.fst'.prod (d.snd'.fst'.prod prefixLinks)

theorem issue_poly :
    ComputableInPolyTime (fun q : Wires × Item => issue q.1 q.2) lineCode commandCode := by
  have r := (snd wiresCode itemCode).snd'.fst'
  exact r.fst'.prod (r.snd'.prod (district_poly.comp query_poly))

attribute [local irreducible] query issue

theorem agenda_poly :
    ComputableInPolyTime (fun q : Board × History => agenda q.1 q.2)
      (encPair boardCode historyCode) dispatchCode := by
  have b := fst boardCode historyCode
  have s := snd boardCode historyCode
  have ws := b.snd'.snd'.snd'
  have on := filterWith enabled_poly s ws
  have bands := mapWith band_poly on b.snd'.fst'
  have commands := mapWith issue_poly on b.snd'.snd'.fst'
  have anchors := (ComputableInPolyTime.map (fst faceCode infoCode)).comp ws
  exact b.fst'.prod (bands.prod (commands.prod anchors))

attribute [local irreducible] agenda

theorem run_poly : ComputableInPolyTime run boardCode answerCode :=
  runDispatch_poly ((length_list wireCode).comp (snd linksCode partsCode).snd'.snd') agenda_poly

end
end Reservations.Paper.Cable.Board
#print axioms Reservations.Paper.Cable.Board.run_poly
