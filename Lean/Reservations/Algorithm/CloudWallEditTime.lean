import CloudWallEdited
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Time bounds for local and collective changes of the low tree. -/
namespace Reservations.Paper.Due
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000
abbrev localTreeCode := encPair linksCode nodeCode
abbrev subTreeCode := encPair linksCode localTreeCode
abbrev changeCode := encPair entryCode pinMenuCode
section
attribute [local irreducible] encPair encList encRat encNat encBool encUnary
attribute [local irreducible] Mate.localEdge treeJob Mate.roads Mate.grow
attribute [local irreducible] service calls Cable.mirror Cable.keepBase

theorem enclosed_poly : ComputableInPolyTime
    (fun p : (Rows × Cell) × Index => enclosed p.1.1 p.1.2 p.2)
    (encPair localTreeCode indexCode) encBool := by
  have q := fst localTreeCode indexCode
  have e := snd localTreeCode indexCode
  exact bool_and' (contains q.fst' e) (Mate.localEdge_poly.comp (((const (0:ℚ)).prod (q.snd'.prod (const []))).prod e))

theorem subTree_poly : ComputableInPolyTime
    (fun p : Rows × Rows × Cell => subTree p.1 p.2.1 p.2.2) subTreeCode linksCode :=
  filterWith enclosed_poly (snd linksCode localTreeCode) (fst linksCode localTreeCode)

attribute [local irreducible] subTree

theorem original_poly : ComputableInPolyTime
    (fun p : Entry × PinMenu => original p.1 p.2) changeCode linksCode := by
  have a := fst entryCode pinMenuCode
  have p := snd entryCode pinMenuCode
  exact subTree_poly.comp (p.fst'.fst'.fst'.fst'.snd'.prod (a.snd'.snd'.fst'.prod p.fst'.snd'.snd'))

theorem atChild_poly : ComputableInPolyTime atChild pinMenuCode linksCode := by
  have p := id' (encIn:=pinMenuCode)
  exact subTree_poly.comp (p.fst'.fst'.fst'.fst'.snd'.prod
    ((Mate.roads_poly.comp p.fst').prod treeJob_poly.snd'.snd'))

attribute [local irreducible] atChild original

theorem fresh_poly : ComputableInPolyTime fresh pinMenuCode linksCode := by
  have p := id' (encIn:=pinMenuCode)
  have y := (Mate.grow_poly.comp (p.fst'.fst'.prod treeJob_poly)).snd'.snd'
  have m := MarkerBuild.mirror_poly.comp atChild_poly
  exact (listAppend indexCode).comp (atChild_poly.prod (Cable.keepBase_poly.comp (y.prod m)))

attribute [local irreducible] fresh

theorem lost_poly : ComputableInPolyTime
    (fun p : Entry × PinMenu => lost p.1 p.2) changeCode linksCode := by
  have y := fresh_poly.comp (snd entryCode pinMenuCode)
  exact MarkerBuild.mirror_poly.comp (Cable.keepBase_poly.comp
    (original_poly.prod (MarkerBuild.mirror_poly.comp y)))

theorem replaced_poly : ComputableInPolyTime
    (fun p : Entry × PinMenu => replaced p.1 p.2) changeCode linksCode := by
  have y := fresh_poly.comp (snd entryCode pinMenuCode)
  exact Cable.keepBase_poly.comp (y.prod (MarkerBuild.mirror_poly.comp original_poly))

attribute [local irreducible] lost replaced

theorem edits_poly : ComputableInPolyTime
    (fun p : Trial × List Entry => edits p.1 p.2) bookCode linksCode := by
  have z := (snd bookCode entryCode).prod service_poly
  have old := flatMapWith (lost_poly.comp z) id' calls_poly
  have new := flatMapWith (replaced_poly.comp z) id' calls_poly
  have t := (fst trialCode tableCode).fst'.fst'.snd'
  exact (listAppend indexCode).comp ((Cable.keepBase_poly.comp (t.prod old)).prod new)
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.edits_poly
