import CloudJointSoftEdges
import CloudJointSoftRepairTime
import CloudSoftRecordTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing deletion lists and recovering edge labels -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2500000
set_option maxRecDepth 12300
section
attribute [local irreducible] encUnary encNat encRat encPair encBits encList encBool

attribute [local irreducible] equalCity Ribbon.adjacent
variable {α : Type} {src : α ↪ List Bool} {z : α → Tender} {u v : α → Cell}
    {n : α → ℕ} {K F : α → Cells} {T : α → List Row} {r : α → Row}
    {a : α → Arc} {L : α → List Ribbon.Item} {E : α → Rows}
    {rows : α → List Cable.Source}

theorem pairTest_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src sidesCode) (hr : ComputableInPolyTime r src rowEnc) :
    ComputableInPolyTime (fun p => pairTest (n p) (a p) (r p)) src encBool :=
  Ribbon.adjacent_poly.comp ((hn.prod ((cons sidesCode).comp (ha.prod (const [])))).prod hr.fst'.fst')

theorem findLabel_time (hn : ComputableInPolyTime n src encUnary)
    (ht : ComputableInPolyTime T src (encList rowEnc)) (ha : ComputableInPolyTime a src sidesCode) :
    ComputableInPolyTime (fun p => findLabel (n p) (T p) (a p)) src positionCode := by
  have x := fst src rowEnc
  have yes := filterWith (pairTest_time (hn.comp x) (ha.comp x) (snd src rowEnc)) id' ht
  have edges := ComputableInPolyTime.map (id' (encIn:=rowEnc)).fst'.snd'
  exact listGetD_binary (encA:=positionCode) (0,0) (edges.comp yes) (const 0)

theorem spent_time (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime L src Ribbon.itemsCode) (hr : ComputableInPolyTime r src rowEnc) :
    ComputableInPolyTime (fun p => spent (n p) (L p) (r p)) src encBool := by
  have a := id' (encIn:=Ribbon.itemCode)
  have P := (ComputableInPolyTime.map (a.fst'.prod a.snd'.snd')).comp hl
  exact Ribbon.adjacent_poly.comp ((hn.prod P).prod hr.fst'.fst')

theorem residual_time (hn : ComputableInPolyTime n src encUnary)
    (ht : ComputableInPolyTime T src (encList rowEnc)) (hl : ComputableInPolyTime L src Ribbon.itemsCode) :
    ComputableInPolyTime (fun p => residual (n p) (T p) (L p)) src (encList rowEnc) := by
  have x := fst src rowEnc
  exact filterWith (bool_not.comp (spent_time (hn.comp x) (hl.comp x) (snd src rowEnc))) id' ht

theorem off_time (hn : ComputableInPolyTime n src encUnary)
    (hu : ComputableInPolyTime u src nodeCode) (hr : ComputableInPolyTime r src rowEnc) :
    ComputableInPolyTime (fun p => off (n p) (u p) (r p)) src encBool := by
  have p := hn.prod hu
  exact bool_not.comp (bool_or' (equalCity_poly.comp (p.prod hr.fst'.fst'.fst'))
    (equalCity_poly.comp (p.prod hr.fst'.fst'.snd')))

theorem stubs_time (hz : ComputableInPolyTime z src tenderCode)
    (hk : ComputableInPolyTime K src nodesCode) (ht : ComputableInPolyTime T src (encList rowEnc))
    (hf : ComputableInPolyTime F src nodesCode) (hl : ComputableInPolyTime L src Ribbon.itemsCode) :
    ComputableInPolyTime (fun p => stubs (z p) (K p) (T p) (F p) (L p)) src
      (encList Basis.testCode) := by
  have p := fst src Ribbon.itemCode
  have x := snd src Ribbon.itemCode
  have v := hz.fst'.fst'.fst'
  have links := (ComputableInPolyTime.map (id' (encIn:=rowEnc)).fst'.fst').comp ht
  have t := (v.fst'.fst'.prod links).prod hk
  have listed := Ribbon.selectedLabels_time (v.comp p) (t.comp p) (hf.comp p) (hl.comp p) x
  exact mapWith (ticket_time (hz.comp p) x.fst' listed) id' hl

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.findLabel_time
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.stubs_time
