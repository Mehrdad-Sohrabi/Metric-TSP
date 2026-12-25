import CloudCoverFairAmountTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Producing the two candidate masks for each member of the sample. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2400000
set_option maxRecDepth 9800

abbrev seenEnc := encPair runEnc nodeCode
abbrev pairViewEnc := encPair nodeCode encNat

section
attribute [local irreducible] encUnary encNat encRat encList encPair amount items forms
  eval select sample

theorem valueAt_poly :
    ComputableInPolyTime (fun p : ((Book × Bits) × Bits) × Row =>
      valueAt p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair seenEnc rowEnc) encBool := by
  have t := fst seenEnc rowEnc
  have r := snd seenEnc rowEnc
  have links := t.fst'.fst'.snd'.snd'
  have a := snd encNat arcEnc
  have u := anyWith (beq a.snd'.fst' (fst encNat arcEnc)) r.fst' links
  have s := fst pairViewEnc arcEnc
  have b := snd pairViewEnc arcEnc
  have yes := anyWith (bool_and' (beq b.snd'.fst' s.snd') (contains s.fst' b.fst'.fst'))
    (t.snd'.prod r.fst') links
  have no := rat_lt' (const 0) (amount_poly.comp (t.fst'.prod r))
  exact ComputableInPolyTime.ite u yes no

attribute [local irreducible] valueAt

theorem indicated_poly (b : Bool) :
    ComputableInPolyTime (fun p : (Book × Bits) × Bits => indicated p.1.1 p.1.2 p.2 b)
      seenEnc nodeCode := by
  have v := (fst seenEnc rowEnc).fst'
  have w := (snd seenEnc rowEnc).snd'.fst'
  have q := eval_poly.comp ((v.fst'.fst'.fst'.prod v.snd').prod w)
  have g := bool_xor.comp (valueAt_poly.prod (bool_and' (const b) q))
  have out := filterWith g id' (fst runEnc nodeCode).fst'.snd'.fst'.fst'
  exact (ComputableInPolyTime.map (fst encNat (encPair nodeCode encRat))).comp out

attribute [local irreducible] indicated

theorem pair_poly {solve : JoinSolver} (hs : ComputableInPolyTime solve simpleEnc linksCode) :
    ComputableInPolyTime (fun p : Book × Bits => pair solve p.1 p.2) runEnc nodesCode := by
  have z := (select_poly hs).comp ((fst bookEnc nodeCode).fst'.snd'.prod items_poly)
  have yes := (indicated_poly true).comp (id'.prod z)
  have no := (indicated_poly false).comp (id'.prod z)
  exact (cons nodeCode).comp (no.prod ((cons nodeCode).comp (yes.prod (const []))))

attribute [local irreducible] pair

theorem trials_poly {solve : JoinSolver} (hs : ComputableInPolyTime solve simpleEnc linksCode)
    (k : ℕ) : ComputableInPolyTime (trials solve k) bookEnc nodesCode := by
  have n := (id' (encIn:=bookEnc)).fst'.fst'
  exact flatMapWith (pair_poly hs) id' ((sample_poly k).comp (n.prod forms_poly))

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.trials_poly
