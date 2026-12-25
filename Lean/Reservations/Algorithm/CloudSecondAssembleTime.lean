import CloudSecondAssemble
import CloudSecondCommonTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The selective pair uses only the reduced lists and the three words
of choices, with polynomial time uniform in the supplied book. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500

abbrev flagsEnc := encList keyEnc
abbrev draftEnc := encPair (encPair bookEnc reductionEnc) flagsEnc
abbrev paperPairEnc := encPair (encPair reductionEnc flagsEnc) seenEnc

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair
    witnessWords agreements commonClauses selectivePair
variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {j : α → Owner}
    {π : α → Reduction} {b : α → Bool} {f : α → Flags}

theorem localClauses_time (hp : ComputableInPolyTime p src bookEnc)
    (hπ : ComputableInPolyTime π src reductionEnc)
    (hf : ComputableInPolyTime f src flagsEnc)
    (hj : ComputableInPolyTime j src ownEnc) (hb : ComputableInPolyTime b src encBool) :
    ComputableInPolyTime (fun x => localClauses (p x) (π x) (f x) (j x) (b x)) src testListEnc := by
  have u := commonClauses_poly.comp (hp.prod hj)
  have z := contains hf (hj.fst'.fst'.prod hb)
  have w := witnessWords_time hp hπ hj hb z
  have a := agreements_time hp hπ hj hb
  have t := (ComputableInPolyTime.map (oneRow_time (id' (encIn:=nodeCode)))).comp
    ((listAppend nodeCode).comp (w.prod a))
  exact (listAppend nodesCode).comp (u.prod t)

attribute [local irreducible] localClauses

theorem bindClauses_time (hp : ComputableInPolyTime p src bookEnc)
    (hπ : ComputableInPolyTime π src reductionEnc)
    (hf : ComputableInPolyTime f src flagsEnc)
    (hj : ComputableInPolyTime j src ownEnc) (hb : ComputableInPolyTime b src encBool) :
    ComputableInPolyTime (fun x => bindClauses (p x) (π x) (f x) (j x) (b x)) src sheetEnc :=
  mapWith (id' (encIn:=clauseEnc)) (hj.fst'.fst'.prod hb) (localClauses_time hp hπ hf hj hb)

attribute [local irreducible] bindClauses

theorem assemble_poly : ComputableInPolyTime (fun x : (Book × Reduction) × Flags =>
    assemble x.1.1 x.1.2 x.2) draftEnc sheetEnc := by
  have t := fst draftEnc ownEnc
  have side := fun b => bindClauses_time t.fst'.fst' t.fst'.snd' t.snd'
    (snd draftEnc ownEnc) (const b)
  have both := (listAppend clauseEnc).comp ((side true).prod (side false))
  have p := (id' (encIn:=draftEnc)).fst'.fst'
  exact flatMapWith both id' p.snd'.fst'.snd'

attribute [local irreducible] assemble

theorem paperPair_poly {solve : JoinSolver} (hs : ComputableInPolyTime solve simpleEnc linksCode) :
    ComputableInPolyTime (fun t : (Reduction × Flags) × Trial =>
      paperPair solve t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2) paperPairEnc nodesCode := by
  have t := id' (encIn:=paperPairEnc)
  have q := assemble_poly.comp ((t.snd'.fst'.fst'.prod t.fst'.fst').prod t.fst'.snd')
  exact (selectivePair_poly hs).comp (q.prod t.snd')

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.paperPair_poly
