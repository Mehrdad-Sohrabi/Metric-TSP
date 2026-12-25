import CloudExteriorSort
import CloudExteriorSingleTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial-time bucket order and suffix generation. -/
namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 1200000
set_option maxRecDepth 8100
abbrev itemEnc := encPair lineEnc (encList lineEnc)

attribute [local irreducible] encRat encUnary encList encPair encBool encNat encBits
  size later
variable {α : Type} {src : α ↪ List Bool} {m : α → ℕ} {D : α → List Line}

theorem bucketLines_time (hm : ComputableInPolyTime m src encUnary)
    (hd : ComputableInPolyTime D src (encList lineEnc)) :
    ComputableInPolyTime (fun x => bucketLines (m x) (D x)) src (encList lineEnc) := by
  have rows := (listReverse encUnary).comp (range.comp (unary_add' hm (const 1)))
  have p := fst src encUnary
  have u := fst (encPair src encUnary) lineEnc
  have z := snd (encPair src encUnary) lineEnc
  have test := decide_eq' (size_time ((hm.comp p).comp u) z.snd'.fst') u.snd'
  exact flatMapWith (filterWith test id' (hd.comp p)) id' rows

theorem scheduled_time (hd : ComputableInPolyTime D src (encList lineEnc)) :
    ComputableInPolyTime (fun x => scheduled (D x)) src (encList itemEnc) := by
  have r := snd src lineEnc
  exact mapWith (r.prod (later_time (hd.comp (fst src lineEnc)) r)) id' hd

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.bucketLines_time
#print axioms Reservations.Exterior.Code.scheduled_time
