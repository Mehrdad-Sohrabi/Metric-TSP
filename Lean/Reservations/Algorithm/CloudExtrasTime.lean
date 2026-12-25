import CloudExtras
import CloudDeletionTime
import CloudSecondWordsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial cost of enumerating all supplementary rows. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

abbrev supplementEnc := encPair bookEnc adviceRowEnc
abbrev complementEnc := encPair supplementEnc adviceRowEnc
abbrev acceptEnc := encPair indexOwnerEnc adviceRowEnc

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair
  slotWord markWord xorBits shiftSlot atLayer occurs reprCode advicePairs hasDouble wordIsSlot

theorem complementMatch_poly :
    ComputableInPolyTime (fun x : (Book × AdviceRow) × AdviceRow =>
      complementMatch x.1.1 x.1.2 x.2) complementEnc encBool := by
  have x := id' (encIn:=complementEnc)
  have n := x.fst'.fst'.fst'.fst'
  have t := x.fst'.snd'.snd'.fst'.prod (x.snd'.fst'.prod (const (encOut:=encBool) true))
  have layer := anyWith (atLayer_poly false) (n.prod t) (binary_range.comp n)
  have y := fst complementEnc encBool
  have b := snd complementEnc encBool
  have z := y.snd'
  have q := y.fst'.snd'
  have p := y.fst'.fst'
  have hi := occurs_poly.comp (((p.fst'.fst'.prod q.fst').prod b).prod z)
  have other := z.fst'.prod (z.snd'.fst'.prod (bool_not.comp z.snd'.snd'))
  have lo := reprCode_time p q.snd'.fst' other (bool_not.comp b)
  exact bool_and' layer (anyWith (bool_and' hi lo) x (const [true,false]))

attribute [local irreducible] complementMatch

theorem extraAccept_poly :
    ComputableInPolyTime (fun x : (Book × Owner) × AdviceRow =>
      extraAccept x.1.1 x.1.2 x.2) acceptEnc encBool := by
  have x := id' (encIn:=acceptEnc)
  have p := x.fst'.fst'
  have n := p.fst'.fst'
  have q := x.snd'
  have single := bool_not.comp (hasDouble_time p x.fst'.snd')
  have y := fst acceptEnc encBool
  have c := snd acceptEnc encBool
  have test := occurs_poly.comp (((y.fst'.fst'.fst'.fst'.prod y.fst'.snd').prod c).prod y.snd')
  have hit := anyWith test x (const [true,false])
  have hi := markWord_poly.comp (n.prod q.fst')
  have lo := markWord_poly.comp (n.prod q.snd'.fst')
  have slot := wordIsSlot_poly.comp (p.prod (xorBits_poly.comp ((n.prod hi).prod lo)))
  have pair := anyWith complementMatch_poly (p.prod q) (advicePairs_poly.comp p)
  exact bool_and' (bool_and' (bool_and' single hit) slot) pair

theorem extraWord_poly :
    ComputableInPolyTime (fun x : Book × AdviceRow => extraWord x.1 x.2)
      supplementEnc nodeCode := by
  have p := fst bookEnc adviceRowEnc
  have q := snd bookEnc adviceRowEnc
  have n := p.fst'.fst'
  exact shiftSlot_time n (markWord_poly.comp (n.prod q.fst')) q.snd'.fst' q.snd'.snd'

attribute [local irreducible] extraAccept extraWord

theorem extrasAt_poly :
    ComputableInPolyTime (fun x : Book × Owner => extrasAt x.1 x.2)
      indexOwnerEnc nodesCode := by
  have p := fst bookEnc ownEnc
  have hits := filterWith extraAccept_poly id' (advicePairs_poly.comp p)
  exact mapWith extraWord_poly p hits

theorem supplementRows_poly : ComputableInPolyTime supplementRows bookEnc nodesCode :=
  flatMapWith extrasAt_poly id' (id' (encIn:=bookEnc)).snd'.fst'.snd'

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.supplementRows_poly
