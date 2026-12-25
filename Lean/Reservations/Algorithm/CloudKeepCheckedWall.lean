import CloudKeepWall
import CloudKeepCreditTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The screened sweep

A second probe with the empty ancestor list checks both sources.
At the last wall all monetary entries still refer to the current
ancestor list. Only admissibility is evaluated with the empty list. -/
namespace Reservations.Paper.Keep.Checked
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500

abbrev Bundle := Nodes × Cards
abbrev bundleEnc := encPair toursEncoding cardsEnc

def lastFree (q : WallStep) :=
  splitReply (((q.1.1.1.1,([] : Nodes)),q.1.1.2,q.2.1.2.2),q.1.2.2)

def answers (q : WallStep) : Flags :=
  ((outcomes q).1,(outcomes q).2.1,(lastFree q).2.1)

def screen (q empty : WallStep) :=
  let p := dispatchData q
  let only := dispatch (p.1,p.2.1,false,true,false)
  let result := dispatch (p.1,p.2.1,answers q)
  ((only.2 == 0) || (outcomes empty).2.1) && (result.2 != 0)

def succeeds (p : Probe) (q : Card) :=
  decide (border (p.1.1.1.1,p.1.1.2) q.1 ≤ 4) &&
    screen (prepare p q) (prepare (p.1,[]) q)

def matchesCell (p : Probe × Node) (q : Card) :=
  let n := Prim.cities (normalize p.1.1.1.1.1)
  within n p.2 q.1 && (within n q.1 p.2 && succeeds p.1 q)

def testCards : Test Bundle := fun p =>
  let n := Prim.cities (normalize p.1.2.1.1.1.1)
  Flex.listedIn n p.1.1.1 p.2 && existsHit p.1.1.2 (matchesCell (p.1.2,p.2))

def run := complete testCards

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair within
  border normalize Prim.cities prepare outcomes dispatchData dispatch splitReply Flex.listedIn

theorem lastFree_poly : ComputableInPolyTime lastFree stepEnc replyEnc := by
  have h : ComputableInPolyTime (fun q : WallStep => q) stepEnc stepEnc := id'
  have hp := h.fst'.fst'
  have raw := hp.fst'.fst'.prod (const (encOut:=toursEncoding) ([] : Nodes))
  have hq := raw.prod (hp.snd'.prod h.snd'.fst'.snd'.snd')
  exact splitReply_poly.comp (hq.prod h.fst'.snd'.snd')

theorem answers_poly : ComputableInPolyTime answers stepEnc flagsEnc :=
  outcomes_poly.fst'.prod (outcomes_poly.snd'.fst'.prod lastFree_poly.snd'.fst')

theorem screen_poly :
    ComputableInPolyTime (fun p : WallStep × WallStep => screen p.1 p.2)
      (encPair stepEnc stepEnc) encBool := by
  have q := fst stepEnc stepEnc
  have p := dispatchData_poly.comp q
  have only := dispatch_poly.comp (p.fst'.prod (p.snd'.fst'.prod (const (false,true,false))))
  have result := dispatch_poly.comp (p.fst'.prod (p.snd'.fst'.prod (answers_poly.comp q)))
  have clear := (outcomes_poly.comp (snd stepEnc stepEnc)).snd'.fst'
  exact bool_and' (bool_or' (only.snd'.beq (const 0)) clear) (result.snd'.bne (const 0))

attribute [local irreducible] screen

theorem succeeds_poly :
    ComputableInPolyTime (fun p : Probe × Card => succeeds p.1 p.2) checkEnc encBool := by
  have a := (fst probeEnc cardEnc).fst'.fst'
  have q := snd probeEnc cardEnc
  have cut := border_poly.comp ((a.fst'.fst'.prod a.snd').prod q.fst')
  have bare := prepare_poly.comp (((fst probeEnc cardEnc).fst'.prod (const [])).prod q)
  exact bool_and' (rat_le' cut (const 4)) (screen_poly.comp (prepare_poly.prod bare))

attribute [local irreducible] succeeds

theorem matchesCell_poly :
    ComputableInPolyTime (fun p : (Probe × Node) × Card => matchesCell p.1 p.2)
      (encPair pairCheckEnc cardEnc) encBool := by
  have hp := fst pairCheckEnc cardEnc
  have q := snd pairCheckEnc cardEnc
  have n := Prim.cities_poly.comp (normalize_poly.comp hp.fst'.fst'.fst'.fst'.fst')
  have h1 := within_poly.comp (n.prod (hp.snd'.prod q.fst'))
  have h2 := within_poly.comp (n.prod (q.fst'.prod hp.snd'))
  exact bool_and' h1 (bool_and' h2 (succeeds_poly.comp (hp.fst'.prod q)))

attribute [local irreducible] matchesCell

theorem testCards_poly : ComputableInPolyTime testCards (testEnc bundleEnc) encBool := by
  have p := fst (encPair bundleEnc probeEnc) natEncoding
  have d := snd (encPair bundleEnc probeEnc) natEncoding
  have n := Prim.cities_poly.comp (normalize_poly.comp p.snd'.fst'.fst'.fst'.fst')
  have hit := Flex.listedIn_poly.comp ((n.prod p.fst'.fst').prod d)
  exact bool_and' hit (hit_poly matchesCell_poly (p.snd'.prod d) p.fst'.snd')

theorem run_poly : ComputableInPolyTime run (ctxEnc bundleEnc) agendaEnc :=
  complete_poly testCards_poly

theorem run_machine : Machine (ctxEnc bundleEnc) agendaEnc run := compile run_poly
end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.run_poly
