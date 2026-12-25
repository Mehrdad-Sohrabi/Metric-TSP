import CloudSecondLedger
import CloudSecondRunTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time for the signed weights of the pinned deterministic join. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500

abbrev chargedEnc := encPair seenEnc rowEnc
abbrev promisedEnc := encPair chargedEnc ownEnc

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair eval matching
    markedOn lanes divides markWord

theorem representative_poly :
    ComputableInPolyTime (fun t : (Book × Bits) × Owner => representative t.1.1 t.1.2 t.2)
      (encPair runEnc ownEnc) encNat := by
  have u := fst runEnc ownEnc
  have a := snd runEnc ownEnc
  have n := u.fst'.fst'.fst'
  have q := markWord_poly.comp (n.prod a)
  have l := lanes_poly.comp u
  have hits := filterWith matching_poly ((n.prod l).prod q) u.fst'.snd'.fst'.fst'
  exact (listHeadDWithInput hits a.snd'.fst').fst'

attribute [local irreducible] representative

theorem promised_poly :
    ComputableInPolyTime (fun t : (Trial × Row) × Owner =>
     promised t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2) promisedEnc encRat := by
  have t := fst chargedEnc ownEnc
  have a := snd chargedEnc ownEnc
  have p := t.fst'.fst'.fst'
  have n := p.fst'.fst'
  have prep := p.prod t.fst'.snd'
  have rep := representative_poly.comp (prep.prod a)
  have mark := markWord_poly.comp (n.prod a)
  have coll := divides_poly.comp ((n.prod (lanes_poly.comp prep)).prod mark)
  have active := markedOn_poly.comp ((n.prod t.fst'.fst'.snd').prod a)
  exact ComputableInPolyTime.ite (beq rep t.snd'.fst')
    (ComputableInPolyTime.ite coll (const 0)
      (ComputableInPolyTime.ite (bool_not.comp active) a.fst'.snd' (const 0))) (const 0)

attribute [local irreducible] promised

theorem ledger_poly :
    ComputableInPolyTime (fun t : Trial × Row => ledger t.1.1.1 t.1.1.2 t.1.2 t.2)
      chargedEnc encRat := by
  have u := fst seenEnc rowEnc
  have i := snd seenEnc rowEnc
  have p := u.fst'.fst'
  have n := p.fst'.fst'
  have l := lanes_poly.comp (p.prod u.snd')
  have coll := divides_poly.comp ((n.prod l).prod i.snd'.fst')
  have evals := eval_poly.comp ((n.prod u.fst'.snd').prod i.snd'.fst')
  have b := ComputableInPolyTime.ite coll (const 0)
    (ComputableInPolyTime.ite (bool_not.comp evals) i.snd'.snd' (const 0))
  exact rat_add' b (rationalSum_poly.comp (mapWith promised_poly id' p.snd'.fst'.snd'))

theorem magnitude_poly : ComputableInPolyTime magnitude encRat encRat :=
  ite_decide (rat_lt' id' (const 0)) (rat_sub' (const 0) id') id'

attribute [local irreducible] ledger magnitude

theorem penalty_poly :
    ComputableInPolyTime (fun t : Trial => penalty t.1.1 t.1.2 t.2) seenEnc encRat := by
  have p := (fst runEnc nodeCode).fst'
  have fees := mapWith (magnitude_poly.comp ledger_poly) id' p.snd'.fst'.fst'
  exact rat_add' (const 1) (rat_mul' (const 2) (rationalSum_poly.comp fees))

theorem charged_poly :
    ComputableInPolyTime (fun t : Trial × Row => charged t.1.1.1 t.1.1.2 t.1.2 t.2)
      chargedEnc encRat := by
  have q := fst seenEnc rowEnc
  have test := contains q.snd' (snd seenEnc rowEnc).fst'
  exact rat_sub' ledger_poly (ComputableInPolyTime.ite test (penalty_poly.comp q) (const 0))

attribute [local irreducible] charged

theorem priced_poly :
    ComputableInPolyTime (fun t : Trial => priced t.1.1 t.1.2 t.2) seenEnc itemsEnc := by
  have a := snd seenEnc arcEnc
  have w := charged_poly.comp ((fst seenEnc arcEnc).prod a.snd')
  exact mapWith (a.fst'.fst'.prod (a.fst'.snd'.prod w)) id' (fst runEnc nodeCode).fst'.snd'.snd'

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.priced_poly
