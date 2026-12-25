import CloudSecondSheet
import CloudSecondQuotientTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Time bound for the full sheet of selective deletion tests. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500

abbrev keyEnc := encPair encNat encBool
abbrev clauseEnc := encPair keyEnc nodesCode
abbrev sheetEnc := encList clauseEnc
abbrev sketchEnc := encPair seekEnc keyEnc
abbrev selectionEnc := encPair sheetEnc seenEnc
abbrev roundsEnc := encPair selectionEnc encUnary

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair lanes divides
  quotientPair

theorem blocked_poly :
    ComputableInPolyTime (fun t : ((ℕ × Rows) × ℕ × Bool) × Clause =>
        blocked t.1.1.1 t.1.1.2 t.1.2 t.2)
      (encPair sketchEnc clauseEnc) encBool := by
  have t := fst sketchEnc clauseEnc
  have c := snd sketchEnc clauseEnc
  exact bool_and' (beq c.fst' t.snd') (allWith divides_poly t.fst' c.snd')

variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {v d : α → Bits}
    {q : α → Sheet} {k : α → ℕ}

theorem allows_time (hq : ComputableInPolyTime q src sheetEnc)
    (hp : ComputableInPolyTime p src bookEnc) :
    ComputableInPolyTime (fun t : ((α × Bits) × Owner) × Bool =>
      allows (q t.1.1.1) (p t.1.1.1) t.1.1.2 t.1.2 t.2) (policyEnc src) encBool := by
  have t := fst (encPair (encPair src nodeCode) ownEnc) encBool
  have b := snd (encPair (encPair src nodeCode) ownEnc) encBool
  have a := hp.comp t.fst'.fst'
  have n := a.fst'.fst'
  have r := lanes_poly.comp (a.prod t.fst'.snd')
  have key := t.snd'.fst'.fst'.prod b
  exact bool_not.comp (anyWith blocked_poly ((n.prod r).prod key) (hq.comp t.fst'.fst'))

attribute [local irreducible] blocked allows

theorem selectiveRun_time (hq : ComputableInPolyTime q src sheetEnc)
    (hp : ComputableInPolyTime p src bookEnc) (hv : ComputableInPolyTime v src nodeCode)
    (hd : ComputableInPolyTime d src nodeCode) (hk : ComputableInPolyTime k src encUnary) :
    ComputableInPolyTime (fun x => selectiveRun (q x) (p x) (v x) (d x) (k x)) src nodeCode :=
  policyRun_time (f:=fun x => allows (q x)) hp hv hd (allows_time hq hp) hk

theorem selectiveRun_poly : ComputableInPolyTime (fun t : (Sheet × Trial) × ℕ =>
    selectiveRun t.1.1 t.1.2.1.1 t.1.2.1.2 t.1.2.2 t.2) roundsEnc nodeCode := by
  have t := fst selectionEnc encUnary
  exact selectiveRun_time t.fst' t.snd'.fst'.fst' t.snd'.fst'.snd' t.snd'.snd'
    (snd selectionEnc encUnary)

attribute [local irreducible] selectiveRun

theorem selectivePair_poly {solve : JoinSolver} (hs : ComputableInPolyTime solve simpleEnc linksCode) :
    ComputableInPolyTime (fun p : Sheet × Trial => selectivePair solve p.1 p.2.1.1 p.2.1.2 p.2.2)
      selectionEnc nodesCode := by
  have t := snd sheetEnc seenEnc
  have z := selectiveRun_poly.comp (id'.prod t.fst'.fst'.fst'.fst')
  exact (quotientPair_poly hs).comp (t.fst'.prod z)

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.selectivePair_poly
