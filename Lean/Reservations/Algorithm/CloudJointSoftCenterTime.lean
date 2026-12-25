import CloudJointSoftCenter
import CloudJointSoftEdgesTime
import CloudBypassTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial bit complexity of the priced decision at each bypass -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2500000
set_option maxRecDepth 12300
section
attribute [local irreducible] encUnary encNat encRat encPair encBits encList encBool

attribute [local irreducible] Cash.baseFee Cash.keep Cash.testFee sale Measure.adjacent
attribute [local irreducible] findLabel residual off stubs
variable {α : Type} {src : α ↪ List Bool} {z : α → Tender} {u v : α → Cell}
    {n : α → ℕ} {K F : α → Cells} {T : α → List Row} {r : α → Row}
    {a : α → Arc} {L : α → List Ribbon.Item} {E : α → Rows}
    {rows : α → List Cable.Source}

theorem contacts_time (hz : ComputableInPolyTime z src tenderCode)
    (hu : ComputableInPolyTime u src nodeCode) :
    ComputableInPolyTime (fun p => contacts (z p) (u p)) src nodesCode := by
  have x := fst src nodeCode
  have v := hz.fst'.fst'.fst'
  have test := Measure.adjacent_poly.comp ((v.comp x).prod
    ((hu.comp x).prod (snd src nodeCode)))
  exact filterWith test id' hz.fst'.fst'.snd'

theorem center_time (hz : ComputableInPolyTime z src tenderCode)
    (ht : ComputableInPolyTime T src (encList rowEnc)) (hu : ComputableInPolyTime u src nodeCode)
    (hv : ComputableInPolyTime v src nodeCode) :
    ComputableInPolyTime (fun p => center (z p) (T p) (u p) (v p)) src Basis.testCode := by
  have n := hz.fst'.fst'.fst'.fst'.fst'
  have a := Pairs.binary (findLabel_time n ht (hu.prod hv))
  have sale := Pairs.binary_sale.comp (lot_time hz hu (contacts_time hz hu))
  exact a.prod (hu.prod sale)

theorem face_time :
    ComputableInPolyTime (fun p : Tender × Index => face p.1 p.2)
      (encPair tenderCode indexCode) encRat := by
  have z := fst tenderCode indexCode
  have n := z.fst'.fst'.fst'.fst'.fst'
  exact Cash.baseFee_poly.comp (z.prod (Cash.toPosition_poly.comp (n.prod (snd tenderCode indexCode))))

theorem packet_time (hz : ComputableInPolyTime z src tenderCode)
    (ht : ComputableInPolyTime T src (encList rowEnc)) (he : ComputableInPolyTime E src linksCode)
    (hr : ComputableInPolyTime rows src (encList Basis.testCode)) :
    ComputableInPolyTime (fun p => packet (z p) (T p) (E p) (rows p)) src Retail.quoteCode := by
  have k := Cash.keep_poly.comp (hz.prod ht)
  have marks := rationalSum_poly.comp (mapWith Cash.testFee_poly hz hr)
  have extra := rationalSum_poly.comp (mapWith face_time hz he)
  have links := (listAppend indexCode).comp (k.fst'.prod he)
  exact (links.prod hr).prod (rat_add' (rat_add' k.snd' extra) marks)

attribute [local irreducible] packet center

theorem bare_time (hz : ComputableInPolyTime z src tenderCode)
    (ht : ComputableInPolyTime T src (encList rowEnc)) :
    ComputableInPolyTime (fun p => bare (z p) (T p)) src Retail.quoteCode :=
  packet_time hz ht (const []) (const [])

theorem normal_time (hz : ComputableInPolyTime z src tenderCode)
    (hk : ComputableInPolyTime K src nodesCode) (ht : ComputableInPolyTime T src (encList rowEnc))
    (hl : ComputableInPolyTime L src Ribbon.itemsCode) :
    ComputableInPolyTime (fun p => normal (z p) (K p) (T p) (L p)) src Retail.quoteCode := by
  have n := hz.fst'.fst'.fst'.fst'.fst'
  exact packet_time hz (residual_time n ht hl) (const []) (stubs_time hz hk ht (const []) hl)

theorem bypass_time {w : α → Basis.Bypass.Choice} (hz : ComputableInPolyTime z src tenderCode)
    (hk : ComputableInPolyTime K src nodesCode) (ht : ComputableInPolyTime T src (encList rowEnc))
    (hu : ComputableInPolyTime u src nodeCode) (hw : ComputableInPolyTime w src Basis.Bypass.choiceCode)
    (hl : ComputableInPolyTime L src Ribbon.itemsCode) :
    ComputableInPolyTime (fun p => bypass (z p) (K p) (T p) (u p) (w p) (L p))
      src Retail.quoteCode := by
  have n := hz.fst'.fst'.fst'.fst'.fst'
  have x := fst src rowEnc
  have test := off_time (n.comp x) (hu.comp x) (snd src rowEnc)
  have keep := filterWith test id' (residual_time n ht hl)
  have step := (cons indexCode).comp (hw.snd'.prod (const []))
  have head := center_time hz ht hu hw.fst'.fst'.fst'
  have one := (cons nodeCode).comp (hu.prod (const []))
  have tail := stubs_time hz hk ht one hl
  exact packet_time hz keep step ((cons Basis.testCode).comp (head.prod tail))

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.bare_time
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.normal_time
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.bypass_time
