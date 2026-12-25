import CloudThirdCode
import CloudSecondRunTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time bounds for locating the leading owner -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9700

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair leading
variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {a : α → Bits}
    {k : α → ℕ} {i : α → Owner} {b : α → Bool}

theorem slotWord_time (hi : ComputableInPolyTime i src ownEnc)
    (hb : ComputableInPolyTime b src encBool) :
    ComputableInPolyTime (fun x => slotWord (i x) (b x)) src nodeCode :=
  ComputableInPolyTime.ite hb hi.snd'.fst'.snd'.fst' hi.snd'.snd'.snd'.fst'

theorem settled_time (hk : ComputableInPolyTime k src encNat)
    (ha : ComputableInPolyTime a src nodeCode) :
    ComputableInPolyTime (fun x => settled (k x) (a x)) src encBool :=
  allWith (binary_lt' (snd encNat encNat) (fst encNat encNat)) hk ha

theorem firstCode_time {β : Type} [Inhabited β] {L : α → List β} {dst : β ↪ List Bool}
    (h : ComputableInPolyTime L src (encList dst)) :
    ComputableInPolyTime (fun x => firstCode (L x)) src (encPair encBool dst) :=
  (bool_not.comp ((listIsEmpty' dst).comp h)).prod (listHeadDWithInput h (const default))

theorem matchLead_poly :
    ComputableInPolyTime (fun q : (ℕ × Bits) × Owner => matchLead q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary nodeCode) ownEnc) encBool := by
  have n := fst (encPair encUnary nodeCode) ownEnc
  have i := snd (encPair encUnary nodeCode) ownEnc
  have a := fst (encPair nodeCode nodeCode) encNat
  have t := snd (encPair nodeCode nodeCode) encNat
  have test := bool_and' (leading_poly.comp (t.prod a.fst')) (leading_poly.comp (t.prod a.snd'))
  exact anyWith test (i.snd'.fst'.snd'.fst'.prod n.snd') (binary_range.comp n.fst')

attribute [local irreducible] firstCode matchLead

theorem leadCode_time (hp : ComputableInPolyTime p src bookEnc)
    (ha : ComputableInPolyTime a src nodeCode) :
    ComputableInPolyTime (fun x => leadCode (p x) (a x)) src (encPair encBool ownEnc) :=
  firstCode_time (filterWith matchLead_poly (hp.fst'.fst'.prod ha) hp.snd'.fst'.snd')
end

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.leadCode_time
