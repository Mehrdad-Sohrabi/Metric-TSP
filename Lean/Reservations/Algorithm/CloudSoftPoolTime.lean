import CloudSoftAdmissions
import CloudSoftRecordTime
import CloudBlockForkTime
import CloudJointParityTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing all three-coordinate witnesses in polynomial time -/
namespace Reservations.Paper.Ribbon
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Flex.Measure
open Paper.Basis Paper.Basis.ScanPrice
set_option maxHeartbeats 410000
set_option maxRecDepth 10200

attribute [local irreducible] encBool encNat encRat encUnary encList encPair equalCity listedIn path
variable {α : Type} {src : α ↪ List Bool} {t : α → Trail}
    {a u : α → Item} {W : α → Cell} {K F C : α → Cells} {v : α → Rate}
    {L : α → List Item}

variable {p : α → History} {r : α → Sections.Panel} {U V : α → Cell}
    {mask : α → Cells} {es : α → Cable.Rows} {w : α → ℚ}
    {z : α → Tender} {T : α → List Row}

attribute [local irreducible] Measure.loss Measure.pair Measure.charged distinctCells Sections.aim
  Sections.admits Cable.odd

theorem assessment_time (hp : ComputableInPolyTime p src historyCode)
    (hu : ComputableInPolyTime U src nodeCode) (hv : ComputableInPolyTime V src nodeCode) :
    ComputableInPolyTime (fun i => assessment (p i) (U i) (V i)) src encRat := by
  unfold assessment
  have cost := loss_poly.comp (hp.fst'.prod hu)
  have amount := pair_poly.comp (hp.fst'.fst'.fst'.prod (hu.prod hv))
  exact rat_sub' (rat_sub' (const 1) cost) amount

attribute [local irreducible] assessment
theorem amount_time (hr : ComputableInPolyTime r src Sections.panelEnc)
    (hu : ComputableInPolyTime U src nodeCode) :
    ComputableInPolyTime (fun i => amount (r i) (U i)) src encRat := by
  have p := fst src nodeCode
  have v := snd src nodeCode
  unfold amount
  have a := hu.comp p
  have b := (hr.comp p)
  have opt := Sections.aim_poly.comp (b.prod (a.prod v))
  have all := filterWith opt id' hr.snd'.fst'
  have one := maxPoly (const 0) (assessment_time b.fst' a v)
  have kept := distinctCells_poly.comp (hr.fst'.fst'.fst'.fst'.fst'.prod all)
  exact rationalSum_poly.comp (mapWith one id' kept)

theorem surcharge_time (hv : ComputableInPolyTime v src rateCode)
    (hf : ComputableInPolyTime F src nodesCode) (hu : ComputableInPolyTime U src nodeCode) :
    ComputableInPolyTime (fun i => surcharge (v i) (F i) (U i)) src encRat := by
  have p := fst src nodeCode
  unfold surcharge
  have kept := distinctCells_poly.comp (hv.fst'.fst'.prod hf)
  have fee := charged_poly.comp ((hv.comp p).prod ((hu.comp p).prod (snd src nodeCode)))
  exact rationalSum_poly.comp (mapWith fee id' kept)

attribute [local irreducible] surcharge amount
theorem accepted_time (hv : ComputableInPolyTime v src rateCode)
    (hf : ComputableInPolyTime F src nodesCode) (hm : ComputableInPolyTime mask src nodesCode)
    (he : ComputableInPolyTime es src linksCode) (hu : ComputableInPolyTime U src nodeCode)
    (hw : ComputableInPolyTime w src encRat) :
    ComputableInPolyTime (fun i => accepted (v i) (F i) (mask i) (es i) (U i) (w i))
      src encBool := by
  unfold accepted
  have even := bool_not.comp (Cable.odd_poly.comp (hu.prod he))
  have free := bool_not.comp (listedIn_poly.comp ((hv.fst'.fst'.prod hm).prod hu))
  have pos := rat_lt' (surcharge_time hv hf hu) hw
  exact bool_and' even (bool_or' ((listIsEmpty' nodeCode).comp hf) (bool_and' free pos))

attribute [local irreducible] accepted
theorem available_time (hr : ComputableInPolyTime r src Sections.panelEnc)
    (hf : ComputableInPolyTime F src nodesCode) (hm : ComputableInPolyTime mask src nodesCode)
    (he : ComputableInPolyTime es src linksCode) (ha : ComputableInPolyTime a src itemCode) :
    ComputableInPolyTime (fun i => available (r i) (F i) (mask i) (es i) (a i))
      src encBool := by
  simp only [available]
  have c := hr.prod (ha.fst'.prod ha.snd'.fst')
  have w := assessment_time hr.fst' ha.fst' ha.snd'.fst'
  have matchPrice := decide_eq' (amount_time hr ha.fst') w
  have ok := accepted_time hr.fst'.fst'.fst' hf hm he ha.fst' w
  exact bool_and' (Sections.aim_poly.comp c)
    (bool_and' (Sections.admits_poly.comp (c.prod ha.snd'.snd')) (bool_and' matchPrice ok))

attribute [local irreducible] available
theorem pool_time (hr : ComputableInPolyTime r src Sections.panelEnc)
    (hf : ComputableInPolyTime F src nodesCode) (hm : ComputableInPolyTime mask src nodesCode)
    (he : ComputableInPolyTime es src linksCode) :
    ComputableInPolyTime (fun i => pool (r i) (F i) (mask i) (es i)) src itemsCode := by
  unfold pool
  have k := hr.snd'.fst'
  have all := Pendant.product_time k (Pendant.product_time k k)
  have p := fst src itemCode
  have test := available_time (hr.comp p) (hf.comp p) (hm.comp p) (he.comp p) (snd src itemCode)
  exact filterWith test id' all

end Reservations.Paper.Ribbon
#print axioms Reservations.Paper.Ribbon.pool_time
