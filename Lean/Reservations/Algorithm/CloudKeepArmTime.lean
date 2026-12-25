import CloudKeepArmSearch
import CloudCoverChannelsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The enumeration has fixed nesting depth. Each candidate pair ranges over
the square of the city list, and there are four such pairs per split. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex SmallCut
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

abbrev blueprintEnc := encPair primarySlotEnc (encPair sidesCode pairEnc)
abbrev armInputEnc := encPair slotInputEnc (encList blueprintEnc)
abbrev armPairEnc := encPair pairEnc pairEnc
abbrev armVoucherEnc := encPair encNat armPairEnc
abbrev armOutputEnc := encPair primarySlotEnc (encPair nodeCode (encPair armVoucherEnc armVoucherEnc))

section
attribute [local irreducible] encPair encNat encList encUnary indices

theorem hitsSide_poly :
    ComputableInPolyTime (fun p : (Cell × Cell) × Pair => hitsSide p.1.1 p.1.2 p.2)
      (encPair sidesCode pairEnc) encBool := by
  have a := fst sidesCode pairEnc
  have b := snd sidesCode pairEnc
  exact bool_and' (contains a.fst' b.fst') (contains a.snd' b.snd')

theorem possibilities_poly :
    ComputableInPolyTime (fun p : (ℕ × Sides) × Cell × ℕ =>
      possibilities p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair slotInputEnc (encPair nodeCode encNat)) (encList pairEnc) := by
  have a := fst slotInputEnc (encPair nodeCode encNat)
  have b := snd slotInputEnc (encPair nodeCode encNat)
  have e := listGetD_binary (encA:=sidesCode) ([],[]) a.snd' b.snd'
  exact filterWith hitsSide_poly (b.fst'.prod e.snd') (indices_poly.comp a.fst')

abbrev choiceArgEnc := encPair sidesCode encNat
theorem choicesFor_poly :
    ComputableInPolyTime (fun p : (ℕ × Sides) × (Cell × Cell) × ℕ =>
      choicesFor p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair slotInputEnc choiceArgEnc) (encList armPairEnc) := by
  have a := fst slotInputEnc choiceArgEnc
  have b := snd slotInputEnc choiceArgEnc
  have u := possibilities_poly.comp (a.prod (b.fst'.fst'.prod b.snd'))
  have v := possibilities_poly.comp (a.prod (b.fst'.snd'.prod b.snd'))
  have elems := mapWith (id' (encIn:=armPairEnc)) (snd (encList pairEnc) pairEnc)
    (fst (encList pairEnc) pairEnc)
  exact flatMapWith elems v u

attribute [local irreducible] possibilities choicesFor

theorem armRow_poly :
    ComputableInPolyTime (fun p : (ℕ × Sides) × Blueprint => armRow p.1.1 p.1.2 p.2)
      (encPair slotInputEnc blueprintEnc) (encList armOutputEnc) := by
  have a := fst slotInputEnc blueprintEnc
  have b := snd slotInputEnc blueprintEnc
  have u := choicesFor_poly.comp (a.prod (b.snd'.fst'.prod b.snd'.snd'.fst'))
  have v := choicesFor_poly.comp (a.prod (b.snd'.fst'.prod b.snd'.snd'.snd'))
  have elems := mapWith (id' (encIn:=encPair armPairEnc armPairEnc))
    (snd (encList armPairEnc) armPairEnc) (fst (encList armPairEnc) armPairEnc)
  have ps := flatMapWith elems v u
  have w := fst blueprintEnc (encPair armPairEnc armPairEnc)
  have c := snd blueprintEnc (encPair armPairEnc armPairEnc)
  have voucher := (w.snd'.snd'.fst'.prod c.fst').prod (w.snd'.snd'.snd'.prod c.snd')
  have pack := w.fst'.prod (w.snd'.fst'.snd'.prod voucher)
  exact mapWith pack b ps

theorem arms_poly :
    ComputableInPolyTime (fun p : (ℕ × Sides) × List Blueprint =>
      arms p.1.1 p.1.2 p.2) armInputEnc (encList armOutputEnc) :=
  flatMapWith armRow_poly (fst slotInputEnc (encList blueprintEnc))
    (snd slotInputEnc (encList blueprintEnc))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.arms_poly
