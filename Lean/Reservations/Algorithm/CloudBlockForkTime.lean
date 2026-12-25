import CloudBlockFork
import CloudSoftAccessTime
import CloudKeepMarketTime
import CloudFlexBVisibleTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Enumerating the constant-size tuples, including both tests of
reachability in the vertex-deleted graph. -/
namespace Reservations.Paper.Basis.Pendant
open Flex Flex.Measure ScanPrice Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2900000
set_option maxRecDepth 12500
abbrev shapeEnc := encPair sidesCode (encPair sidesCode sidesCode)
abbrev setsEnc := encPair (encPair encUnary nodesCode) nodesCode
abbrev eventEnc := encPair historyCode (encPair nodesCode (encList sidesCode))
abbrev searchEnc := encPair historyCode (encPair nodesCode (encList rowEnc))

section
attribute [local irreducible] encNat encRat encUnary encList encPair
attribute [local irreducible] equalCity listedIn Measure.adjacent Ribbon.adjacent Ribbon.access ordinary avoids

theorem product_time {α β γ : Type} {e : α ↪ List Bool} {u : β ↪ List Bool}
    {v : γ ↪ List Bool} {left : α → List β} {right : α → List γ}
    (h : ComputableInPolyTime left e (encList u)) (g : ComputableInPolyTime right e (encList v)) :
    ComputableInPolyTime (fun p => (left p).product (right p)) e (encList (encPair u v)) := by
  have both : ComputableInPolyTime (fun t : β × γ => t) (encPair u v) (encPair u v) := id'
  exact flatMapWith (mapWith both (snd (encList v) u) (fst (encList v) u)) g h

theorem grid_time : ComputableInPolyTime grid nodesCode (encList shapeEnc) := by
  have z : ComputableInPolyTime (fun t : Cells => t) nodesCode (encList nodeCode) := id'
  have a := product_time z z
  exact product_time a (product_time a a)

theorem contained_time :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Cells => contained p.1.1 p.1.2 p.2)
      setsEnc encBool := by
  have d := fst (encPair encUnary nodesCode) nodesCode
  exact bool_not.comp (seesWith (bool_not.comp listedIn_poly) (d.fst'.prod (snd _ _)) d.snd')

theorem same_time :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Cells => same p.1.1 p.1.2 p.2)
      setsEnc encBool := by
  have d := fst (encPair encUnary nodesCode) nodesCode
  exact bool_and' contained_time (contained_time.comp ((d.fst'.prod (snd _ _)).prod d.snd'))

theorem three_time :
    ComputableInPolyTime (fun p : History × Shape => three p.1 p.2)
      (encPair historyCode shapeEnc) encBool := by
  have p := (fst historyCode shapeEnc).fst'
  have a := snd historyCode shapeEnc
  have row := fst (encPair rateCode nodeCode) nodeCode
  have check := Measure.adjacent_poly.comp (row.fst'.prod (row.snd'.prod (snd _ _)))
  have adj := filterWith check (p.fst'.prod a.fst'.fst') p.snd'
  have w := (cons nodeCode).comp (a.fst'.snd'.prod (const []))
  have z := (cons nodeCode).comp (a.snd'.snd'.snd'.prod w)
  have cells := (cons nodeCode).comp (a.snd'.snd'.fst'.prod z)
  exact same_time.comp ((p.fst'.fst'.fst'.prod adj).prod cells)

attribute [local irreducible] three same
theorem test_time :
    ComputableInPolyTime (fun p : (History × Cells × List Arc) × Shape =>
      test p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair eventEnc shapeEnc) encBool := by
  have p := fst eventEnc shapeEnc
  have a := snd eventEnc shapeEnc
  have u := a.fst'.fst'
  have w := a.fst'.snd'
  have v := a.snd'.fst'.fst'
  have y := a.snd'.fst'.snd'
  have x := a.snd'.snd'.fst'
  have z := a.snd'.snd'.snd'
  have n := p.fst'.fst'.fst'.fst'.fst'
  have b := n.prod p.snd'.snd'
  have rest := avoids_poly.comp ((n.prod u).prod p.snd'.fst')
  have sides := b.prod rest
  have nv := Ribbon.access_poly.comp (sides.prod v)
  have ny := Ribbon.access_poly.comp (sides.prod y)
  have reach := bool_and' (listedIn_poly.comp ((n.prod nv).prod x))
    (listedIn_poly.comp ((n.prod ny).prod z))
  have topo := bool_and' (three_time.comp (p.fst'.prod a)) reach
  have z1 := bool_and' (bool_not.comp (equalCity_poly.comp ((n.prod z).prod w))) topo
  have x1 := bool_and' (bool_not.comp (equalCity_poly.comp ((n.prod x).prod w))) z1
  have x2 := bool_and' (bool_not.comp (equalCity_poly.comp ((n.prod x).prod z))) x1
  have uw := bool_and' (Ribbon.adjacent_poly.comp (b.prod (u.prod w))) x2
  have uz := bool_and' (Ribbon.adjacent_poly.comp (b.prod (u.prod z))) uw
  have ux := bool_and' (Ribbon.adjacent_poly.comp (b.prod (u.prod x))) uz
  have yw := bool_and' (bool_not.comp (equalCity_poly.comp ((n.prod y).prod w))) ux
  have vw := bool_and' (bool_not.comp (equalCity_poly.comp ((n.prod v).prod w))) yw
  have yu := bool_and' (bool_not.comp (equalCity_poly.comp ((n.prod y).prod u))) vw
  have vu := bool_and' (bool_not.comp (equalCity_poly.comp ((n.prod v).prod u))) yu
  exact bool_and' (ordinary_poly.comp (p.fst'.prod u)) vu

attribute [local irreducible] grid test
theorem enumerated_time :
    ComputableInPolyTime (fun r : History × Cells × List Row => enumerated r.1 r.2.1 r.2.2)
      searchEnc (encList shapeEnc) := by
  have p := fst historyCode (encPair nodesCode (encList rowEnc))
  have q := snd historyCode (encPair nodesCode (encList rowEnc))
  have arc := (id' (encIn:=rowEnc)).fst'.fst'
  have links := (ComputableInPolyTime.map arc).comp q.snd'
  exact filterWith test_time (p.prod (q.fst'.prod links)) (grid_time.comp q.fst')

end
end Reservations.Paper.Basis.Pendant
#print axioms Reservations.Paper.Basis.Pendant.enumerated_time
