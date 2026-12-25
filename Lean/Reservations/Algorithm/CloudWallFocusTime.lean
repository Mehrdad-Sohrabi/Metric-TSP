import CloudWallEarlyTime
import CloudWallFocus
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Running time for all split and concentration scans -/
namespace Reservations.Paper.Due
open Turing Turing.MultiTapeTM ComputableInPolyTime
open Flex Flex.Measure Cable
set_option maxHeartbeats 2000000
set_option maxRecDepth 9400

abbrev viewCode := encPair evaluationCode linksCode
abbrev childCode := encPair viewCode nodeCode
abbrev pairCode := encPair childCode nodeCode

section
attribute [local irreducible] encPair encList encRat encNat encUnary link vicinity weight
attribute [local irreducible] equalCity PathBoard.span

theorem distinct_poly :
    ComputableInPolyTime (fun p : (View × Cell) × Cell => distinct p.1.1 p.1.2 p.2)
      pairCode encBool := by
  have f := fst childCode nodeCode
  have n := f.fst'.fst'.fst'.fst'.fst'
  have q := n.prod f.fst'.snd'
  have a := PathBoard.span_poly.comp (q.prod f.snd')
  have b := PathBoard.span_poly.comp (q.prod (snd childCode nodeCode))
  exact bool_not.comp (equalCity_poly.comp ((n.prod a).prod b))

attribute [local irreducible] distinct

theorem apart_poly :
    ComputableInPolyTime (fun p : View × Cell => apart p.1 p.2)
      childCode encBool := by
  have h := (fst viewCode nodeCode).fst'
  have a := rat_lt' (const 0) (weight_poly.comp (h.prod (snd viewCode nodeCode)))
  have t := (fst childCode nodeCode).fst'.fst'
  have b := rat_lt' (const 0) (weight_poly.comp (t.prod (snd childCode nodeCode)))
  exact bool_and' a (seesWith (bool_and' b distinct_poly) id' (vicinity_poly.comp h))

theorem separated_poly : ComputableInPolyTime separated viewCode encBool :=
  seesWith apart_poly id' (vicinity_poly.comp (fst evaluationCode linksCode))

theorem misses_poly :
    ComputableInPolyTime (fun p : ((View × Cell) × Cell) × Cell =>
      misses p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair pairCode nodeCode) encBool := by
  have t := fst pairCode nodeCode
  have v := t.fst'.fst'
  have b := snd pairCode nodeCode
  have x := link_poly.comp (v.fst'.fst'.prod (t.fst'.snd'.prod b))
  exact bool_and' (rat_lt' (const 0) x) (distinct_poly.comp ((v.prod t.snd').prod b))

attribute [local irreducible] misses

theorem captures_poly :
    ComputableInPolyTime (fun p : (View × Cell) × Cell => captures p.1.1 p.1.2 p.2)
      pairCode encBool := by
  have h := (fst childCode nodeCode).fst'.fst'
  have pos := rat_lt' (const 0) (weight_poly.comp (h.prod (snd childCode nodeCode)))
  exact bool_and' pos (bool_not.comp (seesWith misses_poly id' (vicinity_poly.comp h)))

theorem concentrated_poly :
    ComputableInPolyTime (fun p : View × Cell => concentrated p.1 p.2)
      childCode encBool :=
  seesWith captures_poly id' (vicinity_poly.comp (fst viewCode nodeCode).fst')

attribute [local irreducible] concentrated

theorem focused_poly : ComputableInPolyTime focused viewCode encBool := by
  have a := (fst evaluationCode linksCode).snd'.fst'.fst'
  have x := id' (encIn:=viewCode)
  exact bool_or' (concentrated_poly.comp (x.prod a.fst')) (concentrated_poly.comp (x.prod a.snd'))
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.separated_poly
#print axioms Reservations.Paper.Due.focused_poly
