import CloudFlexForkPacketTime
import CloudBlockSale
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial-time comparison and collection of the selected quotations -/
namespace Reservations.Paper.Basis.Pendant
open Flex Flex.Measure Cable ScanPrice Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2750000
set_option maxRecDepth 13600

abbrev openEnc := encPair (encPair Cash.queryCode (encList rowEnc)) linksCode
abbrev offerEnc := encPair openEnc encBool
abbrev flagEnc := encPair (encPair encUnary nodesCode) nodesCode

section
attribute [local irreducible] encList encPair encRat encNat encBool encUnary
attribute [local irreducible] listedIn tendered enumerated

theorem clear_poly :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Cells => clear p.1.1 p.1.2 p.2)
      flagEnc encBool := by
  have d := fst (encPair encUnary nodesCode) nodesCode
  exact bool_not.comp (seesWith listedIn_poly (d.fst'.prod (snd _ _)) d.snd')

theorem offers_poly :
    ComputableInPolyTime (fun p : ((((Tender × Cells) × List Row) × Rows) × Bool) =>
      offers p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) offerEnc (encList Retail.quoteCode) := by
  have d := fst openEnc encBool
  have z := d.fst'.fst'.fst'
  have cart := z.prod d.fst'.snd'
  have query := z.fst'.prod (d.fst'.fst'.snd'.prod d.fst'.snd')
  have figures := enumerated_time.comp query
  have all := mapWith tendered_poly (cart.prod d.snd') figures
  exact ComputableInPolyTime.ite (snd openEnc encBool) all (const [])

end
end Reservations.Paper.Basis.Pendant

namespace Reservations.Paper.Basis.Retail
open Flex Flex.Measure Cable ScanPrice Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2450000
set_option maxRecDepth 13000

abbrev displayEnc := encPair quoteCode (encPair (encList quoteCode) (encList quoteCode))
abbrev tableEnc := encPair (encPair Pendant.openEnc nodesCode) quoteCode

def table (z : Tender) (K : Cells) (D : List Row) (es : Rows) (E : Cells)
    (u : Quote) : Display :=
  let ok := Pendant.clear z.1.1.1.1.1 K E
  (u,Cash.offers z K ok,Pendant.offers z K D es ok)

section
attribute [local irreducible] encList encPair encRat encNat encBool encUnary
attribute [local irreducible] Pendant.clear Pendant.offers Cash.offers buy

theorem table_poly :
    ComputableInPolyTime (fun p : (((((Tender × Cells) × List Row) × Rows) × Cells) × Quote) =>
      table p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) tableEnc displayEnc := by
  have d := fst (encPair Pendant.openEnc nodesCode) quoteCode
  have a := d.fst'.fst'.fst'
  have n := a.fst'.fst'.fst'.fst'.fst'.fst'
  have ok := Pendant.clear_poly.comp ((n.prod a.snd').prod d.snd')
  have tree := Cash.offers_poly.comp (a.prod ok)
  have fork := Pendant.offers_poly.comp (d.fst'.prod ok)
  exact (snd (encPair Pendant.openEnc nodesCode) quoteCode).prod (tree.prod fork)

theorem buy_display_poly :
    ComputableInPolyTime (fun w : Display => buy (w.1 :: (w.2.1 ++ w.2.2)))
      displayEnc quoteCode := by
  have head := fst quoteCode (encPair (encList quoteCode) (encList quoteCode))
  have tail := (listAppend quoteCode).comp (snd quoteCode (encPair (encList quoteCode) (encList quoteCode)))
  exact buy_poly.comp ((cons quoteCode).comp (head.prod tail))

theorem choose_poly :
    ComputableInPolyTime (fun p : (((((Tender × Cells) × List Row) × Rows) × Cells) × Quote) =>
      choose p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) tableEnc quoteCode :=
  buy_display_poly.comp table_poly

theorem select_poly : ComputableInPolyTime select displayEnc slipCode :=
  buy_display_poly.fst'

theorem bundle_poly : ComputableInPolyTime bundle (encList slipCode) slipCode := by
  have a := snd encBool slipCode
  exact (flatMapWith a.fst' (const false) id').prod (flatMapWith a.snd' (const false) id')

theorem finish_poly : ComputableInPolyTime finish (encList displayEnc) slipCode :=
  bundle_poly.comp (ComputableInPolyTime.map select_poly)

end
end Reservations.Paper.Basis.Retail
#print axioms Reservations.Paper.Basis.Pendant.offers_poly
#print axioms Reservations.Paper.Basis.Retail.table_poly
#print axioms Reservations.Paper.Basis.Retail.choose_poly
#print axioms Reservations.Paper.Basis.Retail.finish_poly
