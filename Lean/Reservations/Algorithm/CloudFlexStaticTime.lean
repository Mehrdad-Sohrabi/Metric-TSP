import CloudFlexStatic
import CloudJointMarkerBuildTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing ordinary records and both complementary orderings -/
namespace Reservations.Paper.Cable.OldRows
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2400000
set_option maxRecDepth 9800
abbrev facesCode := encPair sidesCode sidesCode
abbrev keysCode := encPair indexCode (encPair indexCode indexCode)
abbrev stampCode := encPair indexCode (encPair encRat encBool)
abbrev factsCode := encPair facesCode keysCode
abbrev sampleCode := encPair stampCode factsCode
abbrev lineCode := encPair sampleCode linksCode
abbrev listCode := encList lineCode
abbrev ruleCode := encPair nodeCode listCode
abbrev markCode := encPair listCode encNat
section
attribute [local irreducible] encPair encNat encRat encList encUnary encBool

theorem skip_poly : ComputableInPolyTime (fun p : City × Line => skip p.1 p.2)
    (encPair nodeCode lineCode) encBool :=
  bool_not.comp (contains (fst nodeCode lineCode) (snd nodeCode lineCode).fst'.fst'.fst'.fst')

theorem remain_poly : ComputableInPolyTime remain ruleCode listCode :=
  filterWith skip_poly (fst nodeCode listCode) (snd nodeCode listCode)

theorem oldPair_poly : ComputableInPolyTime oldPair sampleCode pairRowCode := by
  have z := snd stampCode factsCode
  exact z.fst'.fst'.fst'.prod (z.snd'.fst'.prod z.snd'.snd'.fst')

theorem item_poly : ComputableInPolyTime (fun p : Vectors × Line => item p.1 p.2)
    (encPair fullCode lineCode) Board.itemCode := by
  have a := snd fullCode lineCode
  have b := a.fst'.fst'
  have f := a.fst'.snd'.fst'
  have row := b.snd'.snd'.prod (oldPair_poly.comp a.fst')
  have d := (fst fullCode lineCode).prod (b.snd'.fst'.prod f.fst')
  exact b.fst'.prod (row.prod (d.prod (f.snd'.fst'.prod a.snd')))

theorem items_poly : ComputableInPolyTime (fun p : Vectors × Rule => items p.1 p.2)
    (encPair fullCode ruleCode) (encList Board.itemCode) :=
  (listReverse Board.itemCode).comp
    (mapWith item_poly (fst fullCode ruleCode) (remain_poly.comp (snd fullCode ruleCode)))

theorem issue_poly : ComputableInPolyTime (fun p : List Line × ℕ => issue p.1 p.2)
    markCode Receipt.ticketCode := by
  have j := snd listCode encNat
  have a := (listGetD_binary (encA:=lineCode) default (fst listCode encNat) j).fst'.snd'
  exact j.prod (a.snd'.snd'.snd'.prod a.fst'.snd'.snd')

theorem recover_poly : ComputableInPolyTime (fun p : List Line × ℕ => recover p.1 p.2)
    markCode MarkerBuild.restCode := by
  have a := listGetD_binary (encA:=lineCode) default (fst listCode encNat) (snd listCode encNat)
  exact issue_poly.prod (oldPair_poly.comp a.fst')

theorem tickets_poly : ComputableInPolyTime tickets ruleCode (encList Receipt.ticketCode) :=
  mapWith issue_poly remain_poly (binary_range.comp ((length_list lineCode).comp remain_poly))

theorem marker_poly : ComputableInPolyTime marker ruleCode (encList MarkerBuild.restCode) :=
  (listReverse MarkerBuild.restCode).comp
    (mapWith recover_poly remain_poly (binary_range.comp ((length_list lineCode).comp remain_poly)))

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.items_poly
#print axioms Reservations.Paper.Cable.OldRows.tickets_poly
#print axioms Reservations.Paper.Cable.OldRows.marker_poly

