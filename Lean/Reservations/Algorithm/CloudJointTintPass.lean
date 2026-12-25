import CloudJointTintSelect
import CloudJointTintTime
import CloudJointColorsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing all separating labels in polynomial time -/
namespace Reservations.Paper.Cable.Coloring
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2100000
set_option maxRecDepth 9300

abbrev entryCode := encPair encNat (encPair indexCode (encPair indexCode linksCode))
abbrev entriesCode := encList entryCode
abbrev selectCode := encPair netsCode pairCode
abbrev trialCode := encPair selectCode indexCode
abbrev pruneCode := encPair netsCode indexCode
abbrev labelCode := encPair entriesCode entryCode

section
attribute [local irreducible] encPair encList encNat encUnary

theorem omit_poly : ComputableInPolyTime
    (fun x : Nets × Key => omitName x.1 x.2) pruneCode netsCode := by
  have diff := (snd indexCode indexCode).bne (fst indexCode indexCode)
  have cut := filterWith diff (fst indexCode linksCode) (snd indexCode linksCode)
  exact mapWith cut (snd netsCode indexCode) (fst netsCode indexCode)

attribute [local irreducible] omitName connected
theorem check_poly : ComputableInPolyTime
    (fun x : (Nets × Key × Key) × Key => check x.1.1 x.1.2.1 x.1.2.2 x.2)
    trialCode encBool := by
  have a := fst selectCode indexCode
  have t := snd selectCode indexCode
  have p := a.snd'.fst'
  have q := a.snd'.snd'
  have rest := omit_poly.comp (a.fst'.prod t)
  have lit := connected_poly.comp (p.prod rest)
  exact bool_and' (bool_and' (p.bne t) (q.bne t)) (bool_not.comp (contains lit q))

attribute [local irreducible] check
theorem pick_poly : ComputableInPolyTime
    (fun x : Nets × Key × Key => pick x.1 x.2.1 x.2.2) selectCode indexCode := by
  have ls := (flatten indexCode).comp (fst netsCode pairCode)
  have l := (cons indexCode).comp ((const (0,2)).prod ls)
  have k := (cons indexCode).comp ((const (0,1)).prod l)
  have opts := (cons indexCode).comp ((const (0,0)).prod k)
  exact listHeadDWithInput (filterWith check_poly id' opts) (const default)

theorem prior_poly : ComputableInPolyTime
    (fun x : List Entry × Entry => prior x.1 x.2) labelCode netsCode := by
  have rank := binary_lt' (snd encNat entryCode).fst' (fst encNat entryCode)
  have sub := filterWith rank (snd entriesCode entryCode).fst' (fst entriesCode entryCode)
  have h := (id' (encIn:=entryCode)).snd'.snd'.snd'
  exact (ComputableInPolyTime.map h).comp sub

attribute [local irreducible] prior pick
theorem label_poly : ComputableInPolyTime
    (fun x : List Entry × Entry => label x.1 x.2) labelCode rowCode := by
  have a := snd entriesCode entryCode
  have p := a.snd'.fst'
  have q := a.snd'.snd'.fst'
  have t := pick_poly.comp (prior_poly.prod (p.prod q))
  have l := connected_poly.comp (p.prod (omit_poly.comp (prior_poly.prod t)))
  exact a.fst'.prod (p.prod (q.prod (t.prod l)))

theorem labels_poly : ComputableInPolyTime labels entriesCode rowsCode :=
  mapWith label_poly id' id'
end
end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.labels_poly
