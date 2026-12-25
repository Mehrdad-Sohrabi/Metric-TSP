import CloudThirdCodeWindowTime
import CloudThirdCodeGate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time bounds for checking translates in the current subspace -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair shiftSlot slotWord
  markWord xorBits divides lanes clearRun matching settled
variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {k : α → ℕ}
    {v a d : α → Bits} {L : α → Rows} {i : α → Owner}

theorem passCount_time (hp : ComputableInPolyTime p src bookEnc)
    (hk : ComputableInPolyTime k src encNat) :
    ComputableInPolyTime (fun x => passCount (p x) (k x)) src encUnary :=
  (length_list encNat).comp (filterWith (binary_lt' (snd encNat encNat) (fst encNat encNat))
    hk (binary_range.comp hp.fst'.fst'))

attribute [local irreducible] passCount

theorem currentRows_time (hp : ComputableInPolyTime p src bookEnc)
    (hk : ComputableInPolyTime k src encNat) (hv : ComputableInPolyTime v src nodeCode)
    (hd : ComputableInPolyTime d src nodeCode) :
    ComputableInPolyTime (fun x => currentRows (p x) (k x) (v x) (d x)) src nodesCode := by
  have pins := clearRun_poly.comp (((hp.prod hv).prod hd).prod (passCount_time hp hk))
  exact lanes_poly.comp (hp.prod pins)

attribute [local irreducible] currentRows

theorem inSpan_time (hp : ComputableInPolyTime p src bookEnc)
    (hk : ComputableInPolyTime k src encNat) (hv : ComputableInPolyTime v src nodeCode)
    (hd : ComputableInPolyTime d src nodeCode) (ha : ComputableInPolyTime a src nodeCode) :
    ComputableInPolyTime (fun x => inSpan (p x) (k x) (v x) (d x) (a x)) src encBool :=
  divides_poly.comp ((hp.fst'.fst'.prod (currentRows_time hp hk hv hd)).prod ha)

theorem nonslotCode_time (hp : ComputableInPolyTime p src bookEnc)
    (ha : ComputableInPolyTime a src nodeCode) :
    ComputableInPolyTime (fun x => nonslotCode (p x) (a x)) src encBool := by
  have t := fst (encPair nodeCode ownEnc) encBool
  have b := snd (encPair nodeCode ownEnc) encBool
  have eq := beq t.fst' (slotWord_time t.snd' b)
  have pick := anyWith eq (id' (encIn:=encPair nodeCode ownEnc)) (const [true,false])
  exact bool_not.comp (anyWith pick ha hp.snd'.fst'.snd')

theorem obstructed_time (hp : ComputableInPolyTime p src bookEnc)
    (hk : ComputableInPolyTime k src encNat) (hL : ComputableInPolyTime L src nodesCode)
    (ha : ComputableInPolyTime a src nodeCode) :
    ComputableInPolyTime (fun x => obstructed (p x) (k x) (L x) (a x)) src encBool := by
  have input := (hp.fst'.fst'.prod hL).prod ha
  have pos := bool_and' (settled_time hk ha) (bool_not.comp (divides_poly.comp input))
  exact bool_and' pos (anyWith matching_poly input hp.snd'.fst'.fst')

attribute [local irreducible] obstructed

theorem gateCode_time (hp : ComputableInPolyTime p src bookEnc)
    (hk : ComputableInPolyTime k src encNat) (hv : ComputableInPolyTime v src nodeCode)
    (hd : ComputableInPolyTime d src nodeCode) (ha : ComputableInPolyTime a src nodeCode)
    (hi : ComputableInPolyTime i src ownEnc) :
    ComputableInPolyTime (fun x => gateCode (p x) (k x) (v x) (d x) (a x) (i x)) src encRat := by
  have u := fst src encBool
  have t := hp.comp u
  have L := (currentRows_time hp hk hv hd).comp u
  have arg := shiftSlot_time t.fst'.fst' (ha.comp u) (hi.comp u) (snd src encBool)
  have a₀ := obstructed_time t (hk.comp u) L arg
  have b₀ := divides_poly.comp ((t.fst'.fst'.prod L).prod arg)
  have a₁ := anyWith a₀ (id' (encIn:=src)) (const [true,false])
  have b₁ := anyWith b₀ (id' (encIn:=src)) (const [true,false])
  exact ComputableInPolyTime.ite a₁ (const 0)
    (ComputableInPolyTime.ite b₁ (const (1/2)) (const (1/4)))
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.gateCode_time
