import CloudWallChosen
import CloudWallEntryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial-time selection of the complete spoke forest, grouped by level. -/
namespace Reservations.Paper.Due
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1250000
set_option maxRecDepth 10900
abbrev duoCode := encPair entryCode entryCode
abbrev batchCode := encPair encUnary tableCode

section
attribute [local irreducible] encPair encList encNat encRat encBool encUnary priorIndex
attribute [local irreducible] PathBoard.search

theorem ahead_poly : ComputableInPolyTime (fun p : Entry × Entry => ahead p.1 p.2)
    duoCode encBool := by
  have a := (fst entryCode entryCode).fst'
  have b := (snd entryCode entryCode).fst'
  have x := a.snd'.fst'
  have y := b.snd'.fst'
  have i := a.fst'.snd'.fst'.prod a.snd'.snd'
  have j := b.fst'.snd'.fst'.prod b.snd'.snd'
  exact bool_or' (rat_lt' y x) (bool_and' (decide_eq' y x) (priorIndex_poly.comp (j.prod i)))

theorem sameLevel_poly : ComputableInPolyTime (fun p : Entry × Entry => sameLevel p.1 p.2)
    duoCode encBool :=
  decide_eq' (snd entryCode entryCode).fst'.fst'.fst' (fst entryCode entryCode).fst'.fst'.fst'

attribute [local irreducible] ahead sameLevel

theorem preceding_poly : ComputableInPolyTime (fun p : Entry × Entry => preceding p.1 p.2)
    duoCode encBool :=
  bool_and' sameLevel_poly (bool_and' (snd entryCode entryCode).snd'.snd'.snd'.fst' ahead_poly)

attribute [local irreducible] preceding

theorem priorGraph_poly : ComputableInPolyTime
    (fun p : List Entry × Entry => priorGraph p.1 p.2) (encPair tableCode entryCode) linksCode := by
  have a := snd tableCode entryCode
  have b := (snd entryCode entryCode).fst'.fst'.snd'.snd'
  have pair := (cons indexCode).comp (b.prod ((cons indexCode).comp
    ((b.snd'.prod b.fst').prod (const []))))
  have E := filterWith preceding_poly a (fst tableCode entryCode)
  exact (listAppend indexCode).comp (a.snd'.snd'.fst'.prod (flatMapWith pair a E))

attribute [local irreducible] priorGraph

theorem choose_poly : ComputableInPolyTime
    (fun p : (ℕ × List Entry) × Entry => choose p.1.1 p.1.2 p.2)
    (encPair batchCode entryCode) encBool := by
  have q := fst batchCode entryCode
  have a := snd batchCode entryCode
  have e := a.fst'.fst'.snd'.snd'
  have g := priorGraph_poly.comp (q.snd'.prod a)
  have path := PathBoard.search_poly.comp ((q.fst'.prod g).prod e.fst')
  exact bool_and' a.snd'.snd'.snd'.fst' (bool_not.comp (contains path e.snd'))

attribute [local irreducible] choose

theorem forest_poly : ComputableInPolyTime
    (fun p : ℕ × List Entry => forest p.1 p.2) batchCode tableCode :=
  filterWith choose_poly id' (snd encUnary tableCode)

theorem purchases_poly : ComputableInPolyTime
    (fun p : ℕ × List Entry => purchases p.1 p.2) batchCode Mate.forestCode :=
  (ComputableInPolyTime.map (id' (encIn:=entryCode)).fst'.fst').comp forest_poly
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.purchases_poly
