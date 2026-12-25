import CloudSecondQuotient
import CloudSecondLedgerTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial-time decoding of both quotient masks. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500

abbrev votesEnc := encPair seenEnc nodeCode

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair charged
  eval select priced clearRun

theorem vote_poly :
    ComputableInPolyTime (fun p : (Trial × Bits) × Row =>
      vote p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair votesEnc rowEnc) encBool := by
  have t := fst votesEnc rowEnc
  have r := snd votesEnc rowEnc
  have links := t.fst'.fst'.fst'.snd'.snd'
  have a := snd encNat arcEnc
  have u := anyWith (beq a.snd'.fst' (fst encNat arcEnc)) r.fst' links
  have s := fst pairViewEnc arcEnc
  have b := snd pairViewEnc arcEnc
  have yes := anyWith (bool_and' (beq b.snd'.fst' s.snd') (contains s.fst' b.fst'.fst'))
    (t.snd'.prod r.fst') links
  have no := rat_lt' (const 0) (charged_poly.comp (t.fst'.prod r))
  exact ComputableInPolyTime.ite u yes no

attribute [local irreducible] vote

theorem quote_poly (b : Bool) :
    ComputableInPolyTime (fun p : Trial × Bits => quote p.1.1.1 p.1.1.2 p.1.2 p.2 b)
      votesEnc nodeCode := by
  have v := (fst votesEnc rowEnc).fst'.fst'
  have w := (snd votesEnc rowEnc).snd'.fst'
  have q := eval_poly.comp ((v.fst'.fst'.fst'.prod v.snd').prod w)
  have g := bool_xor.comp (vote_poly.prod (bool_and' (const b) q))
  have out := filterWith g id' (fst seenEnc nodeCode).fst'.fst'.snd'.fst'.fst'
  exact (ComputableInPolyTime.map (fst encNat (encPair nodeCode encRat))).comp out

attribute [local irreducible] quote

theorem quotientPair_poly {solve : JoinSolver} (hs : ComputableInPolyTime solve simpleEnc linksCode) :
    ComputableInPolyTime (fun p : Trial => quotientPair solve p.1.1 p.1.2 p.2) seenEnc nodesCode := by
  have z := (select_poly hs).comp ((fst runEnc nodeCode).fst'.fst'.snd'.prod priced_poly)
  have yes := (quote_poly true).comp (id'.prod z)
  have no := (quote_poly false).comp (id'.prod z)
  exact (cons nodeCode).comp (no.prod ((cons nodeCode).comp (yes.prod (const []))))

attribute [local irreducible] quotientPair

theorem clearTrials_poly {solve : JoinSolver} (hs : ComputableInPolyTime solve simpleEnc linksCode) :
    ComputableInPolyTime (fun p : Trial => clearTrials solve p.1.1 p.1.2 p.2) seenEnc nodesCode := by
  have t := fst runEnc nodeCode
  have z := clearRun_poly.comp (id'.prod t.fst'.fst'.fst')
  exact (quotientPair_poly hs).comp (t.prod z)

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.clearTrials_poly
