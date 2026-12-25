import CloudJointMatePulseBound
import CloudWallThroughTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time of the concrete switching step, including the
two reconnection checks and the ordinary parity replay. -/

namespace Reservations.Paper.Due
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1800000
set_option maxRecDepth 11900

abbrev snapshotCode := encPair (encPair batchCode linksCode) Mate.Post.stageCode
abbrev moveCode := encPair snapshotCode duoCode

section
attribute [local irreducible] encPair encList encNat encRat encBool encUnary
  pinned linkOf without mirror travel shares liveGraph options replay odd treeJob

theorem allowed_poly : ComputableInPolyTime
    (fun p : (((ℕ × List Entry) × Rows) × Stage) × OptionPair =>
      allowed p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    moveCode encBool := by
  have x := fst snapshotCode duoCode
  have v := snd snapshotCode duoCode
  have s := x.snd'
  have n := x.fst'.fst'.fst'
  have E := x.fst'.fst'.snd'
  have cur := x.fst'.snd'
  have old := linkOf_poly.comp v.fst'
  have pin := pinned_poly.comp s.fst'.snd'
  have fixed := without_poly.comp (old.prod cur)
  have g := liveGraph_poly.comp (((E.prod s.fst'.fst').prod s.snd').prod fixed)
  have different := bool_not.comp (shares_poly.comp ((n.prod v.snd').prod pin))
  have mem := contains (MarkerBuild.mirror_poly.comp cur) old
  have e := (n.prod g).prod old
  have near := travel_poly.comp (e.prod (linkOf_poly.comp pin))
  have far := travel_poly.comp (e.prod (linkOf_poly.comp v.snd'))
  exact bool_and' different (bool_and' mem (bool_and' near far))

attribute [local irreducible] allowed

theorem chosenPair_poly : ComputableInPolyTime
    (fun p : ((ℕ × List Entry) × Rows) × Stage => chosenPair p.1.1.1 p.1.1.2 p.1.2 p.2)
    snapshotCode duoCode := by
  have choices := options_poly.comp (id' (encIn:=snapshotCode)).snd'
  exact listGetD_binary (encA:=duoCode) default (filterWith allowed_poly id' choices) (const 0)

attribute [local irreducible] chosenPair

theorem pulse_poly : Mate.Post.Timed pulse := by
  have q := id' (encIn:=Mate.Post.pulseCode)
  have s := q.snd'
  have cur := q.fst'.snd'
  have ord := q.fst'.fst'.snd'
  have t := chosenPair_poly.comp ((q.fst'.fst'.fst'.prod cur).prod s)
  have removed := without_poly.comp ((linkOf_poly.comp t.fst').prod cur)
  have kept := replay_poly.comp (cur.prod ord)
  have joined := (listAppend indexCode).comp (removed.prod kept)
  have side := (treeJob_poly.comp s.fst'.snd').snd'.snd'
  have hit := odd_poly.comp (side.prod joined)
  have near := linkOf_poly.comp (pinned_poly.comp s.fst'.snd')
  have next := ite' hit (linkOf_poly.comp t.snd') near
  exact (cons indexCode).comp (next.prod removed)
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.pulse_poly
