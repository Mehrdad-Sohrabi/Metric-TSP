import CloudSoftObjectiveTime
import CloudJointSoftRaceTime
import CloudJointSoftEngine
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Composing the interval optimizer with the block and bypass scans -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2500000
set_option maxRecDepth 12300
section
attribute [local irreducible] encUnary encNat encRat encPair encBits encList encBool

attribute [local irreducible] Ribbon.optimize row take Basis.Bypass.options bare normal Sections.pivots
variable {α : Type} {src : α ↪ List Bool} {z : α → Tender} {u v : α → Cell}
    {n : α → ℕ} {K F : α → Cells} {T : α → List Row} {r : α → Row}
    {a : α → Arc} {L : α → List Ribbon.Item} {E : α → Rows}
    {rows : α → List Cable.Source}

variable {w : α → Basis.Bypass.Choice}

theorem mask_time (hw : ComputableInPolyTime w src Basis.Bypass.choiceCode) :
    ComputableInPolyTime (fun p => [(w p).1.1.1,(w p).1.1.2,(w p).1.2.1,(w p).1.2.2])
      src nodesCode := by
  have s := cons nodeCode
  have m := hw.fst'
  have c := s.comp (m.snd'.snd'.prod (const []))
  have d := s.comp (m.snd'.fst'.prod c)
  have e := s.comp (m.fst'.snd'.prod d)
  exact s.comp (m.fst'.fst'.prod e)

theorem submit_time (hz : ComputableInPolyTime z src tenderCode)
    (hk : ComputableInPolyTime K src nodesCode) (ht : ComputableInPolyTime T src (encList rowEnc))
    (he : ComputableInPolyTime E src linksCode) (hu : ComputableInPolyTime u src nodeCode)
    (hw : ComputableInPolyTime w src Basis.Bypass.choiceCode) :
    ComputableInPolyTime (fun p => submit (z p) (K p) (T p) (E p) (u p) (w p)) src candidateCode := by
  have f := (cons nodeCode).comp (hu.prod (const []))
  exact row_time hz hk ht he hu hw (Ribbon.optimize_time hz hk ht he f (mask_time hw))

attribute [local irreducible] submit

theorem edited_time (hz : ComputableInPolyTime z src tenderCode)
    (hk : ComputableInPolyTime K src nodesCode) (ht : ComputableInPolyTime T src (encList rowEnc))
    (he : ComputableInPolyTime E src linksCode) (hu : ComputableInPolyTime u src nodeCode) :
    ComputableInPolyTime (fun p => edited (z p) (K p) (T p) (E p) (u p)) src Retail.quoteCode := by
  have choices := Basis.Bypass.options_time.comp (((hz.fst'.prod hk).prod ht).prod hu)
  have x := fst src Basis.Bypass.choiceCode
  have proc := submit_time (hz.comp x) (hk.comp x) (ht.comp x) (he.comp x)
    (hu.comp x) (snd src Basis.Bypass.choiceCode)
  exact take_time.fst'.comp (mapWith proc id' choices)

theorem ordinary_time (hz : ComputableInPolyTime z src tenderCode)
    (hk : ComputableInPolyTime K src nodesCode) (ht : ComputableInPolyTime T src (encList rowEnc))
    (he : ComputableInPolyTime E src linksCode) :
    ComputableInPolyTime (fun p => ordinary (z p) (K p) (T p) (E p)) src Retail.quoteCode := by
  have test := unary_le' (const 3) ((length_list nodeCode).comp hk)
  have list := Ribbon.optimize_time hz hk ht he (const []) (const [])
  exact ite_decide test (normal_time hz hk ht list) (bare_time hz ht)

attribute [local irreducible] ordinary edited

theorem answer_time :
    ComputableInPolyTime (fun p : (Sections.Entry × Rows) × Sections.Block =>
      answer p.1.1 p.1.2 p.2) Sections.askEnc Retail.quoteCode := by
  have a := fst Sections.queryEnc Sections.blockEnc
  have b := snd Sections.queryEnc Sections.blockEnc
  have hz := a.fst'.fst'.fst'
  have hk := b.fst'
  have ht := b.snd'.fst'
  have he := a.snd'
  have side := (listIsEmpty' nodeCode).comp Sections.pivots_poly
  have u := listGetD_binary (encA:=nodeCode) [] Sections.pivots_poly (const 0)
  exact ite' side (ordinary_time hz hk ht he) (edited_time hz hk ht he u)

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.answer_time
