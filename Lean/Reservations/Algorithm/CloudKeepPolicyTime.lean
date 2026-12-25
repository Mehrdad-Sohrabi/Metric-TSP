import CloudKeepPolicy
import CloudKeepCreditTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Turing bounds for site comparisons -/
namespace Reservations.Paper.Flex.Sign
open Turing Turing.MultiTapeTM ComputableInPolyTime Column
set_option maxHeartbeats 1650000
set_option maxRecDepth 6800

abbrev pairRat := encPair encRat encRat
abbrev endCode := encPair nodeCode (encPair pairRat (encPair encBool (encPair encBool encBool)))
abbrev siteCode := encPair (encPair endCode endCode) (encPair pairRat (encPair encBool encBool))
abbrev sideCode := encPair siteCode encBool
abbrev wallSiteCode := encPair encNat siteCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem datum_poly : ComputableInPolyTime (fun p : Site × Bool => datum p.1 p.2)
    sideCode endCode := by
  have ab := (fst siteCode encBool).fst'
  exact ComputableInPolyTime.ite (snd siteCode encBool) ab.snd' ab.fst'

theorem small_poly : ComputableInPolyTime small siteCode encBool := by
  have ab := (id' (encIn:=siteCode)).fst'
  exact bool_not.comp (rat_le' ab.fst'.snd'.fst'.fst' ab.snd'.snd'.fst'.fst')

theorem bigger_poly : ComputableInPolyTime bigger siteCode encRat := by
  have ab := (id' (encIn:=siteCode)).fst'
  have u := ab.fst'.snd'.fst'.fst'
  have v := ab.snd'.snd'.fst'.fst'
  simp only [show bigger = fun a => if a.1.1.2.1.1 ≤ a.1.2.2.1.1 then a.1.2.2.1.1
      else a.1.1.2.1.1 from funext fun _ => max_def _ _]
  exact ite_decide (rat_le' u v) v u

attribute [local irreducible] datum small bigger

theorem high_poly : ComputableInPolyTime high siteCode encBool :=
  bool_and' (rat_le' (const fH) (id' (encIn:=siteCode)).snd'.fst'.fst')
    (rat_lt' (const y) bigger_poly)

theorem upper_poly : ComputableInPolyTime upper siteCode encBool := by
  have t := (id' (encIn:=siteCode)).snd'
  have low := bool_not.comp (rat_le' t.fst'.fst' (const 0.5))
  exact bool_and' (bool_and' (bool_and' (bool_and' high_poly low) (bool_not.comp t.snd'.snd'))
    t.snd'.fst') (rat_le' t.fst'.snd' t.fst'.fst')

theorem low_poly : ComputableInPolyTime low siteCode encBool := by
  have a := id' (encIn:=siteCode)
  have s := datum_poly.comp (a.prod small_poly)
  have l := datum_poly.comp (a.prod (bool_not.comp small_poly))
  exact bool_and' (rat_lt' a.snd'.fst'.fst' (const k0))
    (bool_or' (bool_not.comp s.snd'.snd'.fst') (bool_not.comp l.snd'.snd'.fst'))

theorem mixed_poly : ComputableInPolyTime mixed siteCode encBool := by
  have s := datum_poly.comp ((id' (encIn:=siteCode)).prod small_poly)
  exact ComputableInPolyTime.ite s.snd'.snd'.fst' (rat_le' bigger_poly (const Sites.yPlus))
    (rat_le' bigger_poly (const (Sites.y+0.025)))

theorem spare_poly : ComputableInPolyTime spare siteCode encBool := by
  have a := id' (encIn:=siteCode)
  exact rat_lt' (const 0) (rat_sub' (rat_sub' (const 1) a.snd'.fst'.fst') a.fst'.fst'.snd'.fst'.snd')

attribute [local irreducible] high upper low mixed spare

theorem available_poly : ComputableInPolyTime (fun p : Site × Bool => available p.1 p.2)
    sideCode encBool := by
  have a := fst siteCode encBool
  have e := datum_poly
  have first := bool_and' (low_poly.comp a) a.snd'.snd'.fst'
  have middle := bool_and' (bool_and' first (bool_not.comp e.snd'.snd'.fst'))
    (rat_le' e.snd'.fst'.fst' (const y))
  exact bool_and' (bool_and' middle (rat_le' e.snd'.fst'.snd' (const theta)))
    e.snd'.snd'.snd'.fst'

theorem openEnd_poly : ComputableInPolyTime (fun p : Site × Bool => openEnd p.1 p.2)
    sideCode encBool :=
  bool_and' (bool_not.comp datum_poly.snd'.snd'.fst') (bool_not.comp available_poly)

theorem mate_poly : ComputableInPolyTime (fun p : Site × Bool => mate p.1 p.2)
    sideCode encBool := by
  have a := fst siteCode encBool
  have keep := bool_or' (openEnd_poly.comp (a.prod (const false))) (openEnd_poly.comp (a.prod (const true)))
  have hit := bool_or' (rat_le' datum_poly.snd'.fst'.fst' (const y))
    (bool_and' (mixed_poly.comp a) (bool_not.comp datum_poly.snd'.snd'.fst'))
  exact bool_and' (bool_and' (bool_and' (low_poly.comp a) keep) hit) (spare_poly.comp a)

theorem piece_poly : ComputableInPolyTime (fun p : Site × Bool => piece p.1 p.2)
    sideCode encBool := by
  have a := fst siteCode encBool
  have on := bool_or' (rat_lt' a.snd'.fst'.fst' (const k0))
    (bool_and' (high_poly.comp a) (beq (snd siteCode encBool) (small_poly.comp a)))
  exact bool_and' (bool_and' (rat_le' datum_poly.snd'.fst'.fst' (const Sites.yPlus)) on)
    datum_poly.snd'.snd'.snd'.snd'

end
end Reservations.Paper.Flex.Sign
#print axioms Reservations.Paper.Flex.Sign.mate_poly
