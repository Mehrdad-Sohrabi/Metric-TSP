import CloudJointSoftRepair
import CloudKeepOpenTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for computing soft reservation records -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2100000
set_option maxRecDepth 10000

abbrev quotePos := encPair encRat positionCode

section
attribute [local irreducible] encUnary encNat encRat encPair encBits encList
attribute [local irreducible] sale Cash.baseFee Cable.Market.best

variable {α : Type} {e : α ↪ List Bool} {z : α → Tender} {u : α → Cell} {D : α → Cells}
    (hz : ComputableInPolyTime z e tenderCode)
    (hu : ComputableInPolyTime u e nodeCode)
    (hd : ComputableInPolyTime D e nodesCode)

include hz hu hd in
theorem lot_time :
    ComputableInPolyTime (fun p => lot (z p) (u p) (D p)) e arcCode :=
  hz.fst'.fst'.fst'.prod (hu.prod ((flatten encNat).comp hd))

include hz hu hd in
theorem prices_time :
    ComputableInPolyTime (fun p => prices (z p) (u p) (D p)) e (encList quotePos) :=
  mapWith (Cash.baseFee_poly.prod (snd tenderCode positionCode)) hz
    (sale_poly.comp (lot_time hz hu hd))

theorem low_time :
    ComputableInPolyTime Cable.Market.low (encList quotePos) positionCode := by
  have l := fst quotePos quotePos
  have r := snd quotePos quotePos
  have cmp : ComputableInPolyTime Cable.Market.cheaper (encPair quotePos quotePos) encBool :=
    bool_or' (rat_lt' r.fst' l.fst') (bool_and' (decide_eq' l.fst' r.fst')
      (binary_lt' (tie_poly.comp (Pairs.binary l.snd')) (tie_poly.comp (Pairs.binary r.snd'))))
  exact (Cable.Market.best_poly cmp (0,0,0)).snd'

include hz hu hd in
theorem backup_time :
    ComputableInPolyTime (fun p => backup (z p) (u p) (D p)) e positionCode :=
  low_time.comp (prices_time hz hu hd)

include hz hu hd in
theorem ticket_time :
    ComputableInPolyTime (fun p => ticket (z p) (u p) (D p)) e Basis.testCode :=
  (Pairs.binary (backup_time hz hu hd)).prod
    (hu.prod (Pairs.binary_sale.comp (lot_time hz hu hd)))

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.ticket_time
