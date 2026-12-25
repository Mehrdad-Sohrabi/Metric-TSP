import CloudCoverCanonicalBook
import CloudCoverCanonicalWeightsTime
import CloudCoverFairAmountTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Materializing all rows, owners and live links costs polynomial
time in the encoded grouped instance. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Fair
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000

open Fair.Search

abbrev printEnc := encPair signEnc wireEnc
abbrev positionEnc := encPair signEnc encUnary

section
attribute [local irreducible] encUnary encNat encIntBin encRat encList encPair form paired plant
  mate loose leftRows full owners aggregate width sheet

theorem liveWires_poly : ComputableInPolyTime liveWires sheetEnc wiresEnc := by
  have v := (snd encBool wireEnc).snd'
  exact filterWith (bool_not.comp (beq v.fst' v.snd')) (const true) full_poly

theorem firstWire_poly :
    ComputableInPolyTime (fun p : Sheet × Wire => firstWire p.1 p.2) removeEnc encBool := by
  have n := bool_not.comp (beq form_poly (const []))
  have w := fst removeEnc wireEnc
  have t := snd removeEnc wireEnc
  have same := beq (form_poly.comp (w.fst'.prod t)) (form_poly.comp w)
  have less := binary_lt' t.fst' w.snd'.fst'
  have seen := anyWith (bool_and' same less) id' (full_poly.comp (fst sheetEnc wireEnc))
  exact bool_and' n (bool_not.comp seen)

attribute [local irreducible] liveWires firstWire

theorem printRow_poly :
    ComputableInPolyTime (fun p : Source × Wire => printRow p.1 p.2) printEnc rowEnc := by
  have x := fst signEnc wireEnc
  have w := snd signEnc wireEnc
  have p := (sheet_poly.comp x).prod w
  have a := form_poly.comp p
  have r := aggregate_poly.comp (x.prod a)
  have c := ComputableInPolyTime.ite (firstWire_poly.comp p) r (const 0)
  exact w.fst'.prod (a.prod c)

attribute [local irreducible] printRow

theorem printOwner_poly :
    ComputableInPolyTime (fun p : Source × ℕ => printOwner p.1 p.2) positionEnc ownEnc := by
  have x := fst signEnc encUnary
  have k := snd signEnc encUnary
  have s := sheet_poly.comp x
  have v := listGetDWithInput (owners_poly.comp s) k default
  have z := paired_poly.comp (s.prod v)
  have q := aggregate_poly.comp (x.prod z)
  have p := unary_to_binary.comp (unary_add' (width_poly.comp s) k)
  have l := plant_poly.comp (s.fst'.prod v)
  have r := mate_poly.comp (s.fst'.prod v)
  exact (p.prod q).prod ((printRow_poly.comp (x.prod l)).prod (printRow_poly.comp (x.prod r)))

theorem printLink_poly :
    ComputableInPolyTime (fun p : Source × ℕ => printLink p.1 p.2) positionEnc Fair.Search.arcEnc := by
  have x := fst signEnc encUnary
  have k := snd signEnc encUnary
  have w := listGetDWithInput (liveWires_poly.comp (sheet_poly.comp x)) k default
  exact ((unary_to_binary.comp k).prod w.snd').prod (printRow_poly.comp (x.prod w))

attribute [local irreducible] printOwner printLink

theorem book_poly : ComputableInPolyTime book signEnc bookEnc := by
  have l := (length_list rowTagEnc).comp (owners_poly.comp sheet_poly)
  have n := unary_add' (width_poly.comp sheet_poly) l
  have h := unary_add' sheet_poly.fst' (const 1)
  have r := mapWith printRow_poly id' (full_poly.comp sheet_poly)
  have k := mapWith printOwner_poly id' (range.comp l)
  have m := (length_list wireEnc).comp (liveWires_poly.comp sheet_poly)
  have v := mapWith printLink_poly id' (range.comp m)
  exact (n.prod h).prod ((r.prod k).prod v)

end
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.book_poly
