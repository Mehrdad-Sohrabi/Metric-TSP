import CloudJointSoftRace
import CloudJointSoftCenterTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Bit complexity of the endpoint correction and minimum comparison -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2500000
set_option maxRecDepth 12300
section
attribute [local irreducible] encUnary encNat encRat encPair encBits encList encBool

attribute [local irreducible] Cable.odd bypass Cable.Market.best Column.B
variable {α : Type} {src : α ↪ List Bool} {z : α → Tender} {u v : α → Cell}
    {n : α → ℕ} {K F : α → Cells} {T : α → List Row} {r : α → Row}
    {a : α → Arc} {L : α → List Ribbon.Item} {E : α → Rows}
    {rows : α → List Cable.Source}

variable {w : α → Basis.Bypass.Choice}

abbrev candidateCode := encPair Retail.quoteCode encRat

theorem take_time :
    ComputableInPolyTime take (encList candidateCode) candidateCode := by
  have cmp : ComputableInPolyTime better (encPair candidateCode candidateCode) encBool :=
    rat_lt' (snd candidateCode candidateCode).snd' (fst candidateCode candidateCode).snd'
  exact Cable.Market.best_poly cmp ((([],[]),0),0)

theorem oddFee_time (he : ComputableInPolyTime E src linksCode)
    (hu : ComputableInPolyTime u src nodeCode) :
    ComputableInPolyTime (fun p => oddFee (E p) (u p)) src encRat :=
  ite' (Cable.odd_poly.comp (hu.prod he)) (const 1) (const 0)

theorem charge_time (hz : ComputableInPolyTime z src tenderCode)
    (he : ComputableInPolyTime E src linksCode)
    (hw : ComputableInPolyTime w src Basis.Bypass.choiceCode) :
    ComputableInPolyTime (fun p => charge (z p) (E p) (w p)) src encRat := by
  have m := hw.fst'.snd'
  have price := rat_mul' hz.fst'.fst'.fst'.snd' (const Column.B)
  exact rat_mul' price (rat_add' (oddFee_time he m.fst') (oddFee_time he m.snd'))

attribute [local irreducible] charge

theorem row_time (hz : ComputableInPolyTime z src tenderCode)
    (hk : ComputableInPolyTime K src nodesCode) (ht : ComputableInPolyTime T src (encList rowEnc))
    (he : ComputableInPolyTime E src linksCode) (hu : ComputableInPolyTime u src nodeCode)
    (hw : ComputableInPolyTime w src Basis.Bypass.choiceCode)
    (hl : ComputableInPolyTime L src Ribbon.itemsCode) :
    ComputableInPolyTime (fun p => row (z p) (K p) (T p) (E p) (u p) (w p) (L p))
      src candidateCode := by
  have offer := bypass_time hz hk ht hu hw hl
  exact offer.prod (rat_add' offer.snd' (charge_time hz he hw))

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.row_time
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.take_time
