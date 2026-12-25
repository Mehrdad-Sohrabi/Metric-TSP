import CloudWallWindow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Binary time bound for the cumulative mass and degree tests. -/
namespace Reservations.Paper.Due
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1400000
set_option maxRecDepth 10500

abbrev zoneCode := encPair encRat nodeCode
abbrev localCode := encPair batchCode zoneCode
abbrev creditCode := encPair encRat entryCode
abbrev triggerCode := encPair tableCode (encPair tableCode encRat)

section
attribute [local irreducible] encPair encList encRat encNat encBool encUnary
attribute [local irreducible] choose equalCity

theorem zone_poly : ComputableInPolyTime zone entryCode zoneCode := by
  have p := id' (encIn:=entryCode)
  exact p.fst'.fst'.fst'.prod p.snd'.fst'.snd'

theorem belongs_poly : ComputableInPolyTime
    (fun p : (ℕ × Zone) × Entry => belongs p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary zoneCode) entryCode) encBool := by
  have q := fst (encPair encUnary zoneCode) entryCode
  have a := snd (encPair encUnary zoneCode) entryCode
  exact bool_and' (decide_eq' a.fst'.fst'.fst' q.snd'.fst')
    (equalCity_poly.comp ((q.fst'.prod a.snd'.fst'.snd').prod q.snd'.snd'))

attribute [local irreducible] belongs

theorem area_poly : ComputableInPolyTime
    (fun p : (ℕ × List Entry) × Zone => area p.1.1 p.1.2 p.2) localCode tableCode := by
  have p := id' (encIn:=localCode)
  exact filterWith belongs_poly (p.fst'.fst'.prod p.snd') p.fst'.snd'

theorem spokes_poly : ComputableInPolyTime
    (fun p : (ℕ × List Entry) × Zone => spokes p.1.1 p.1.2 p.2) localCode tableCode :=
  filterWith choose_poly (fst batchCode zoneCode) area_poly

theorem fundedAt_poly : ComputableInPolyTime
    (fun p : ℚ × Entry => fundedAt p.1 p.2) creditCode encRat := by
  have a := snd encRat entryCode
  exact ite_decide (rat_le' a.fst'.snd'.fst' (fst encRat entryCode))
    a.snd'.snd'.snd'.snd' (const 0)

theorem countedAt_poly : ComputableInPolyTime
    (fun p : ℚ × Entry => countedAt p.1 p.2) creditCode encRat := by
  have a := snd encRat entryCode
  exact ite_decide (rat_le' a.fst'.snd'.fst' (fst encRat entryCode)) (const 1) (const 0)

attribute [local irreducible] fundedAt countedAt

theorem through_poly : ComputableInPolyTime
    (fun p : List Entry × ℚ => through p.1 p.2) (encPair tableCode encRat) encRat :=
  rationalSum_poly.comp (mapWith fundedAt_poly (snd tableCode encRat) (fst tableCode encRat))

theorem degree_poly : ComputableInPolyTime
    (fun p : List Entry × ℚ => degree p.1 p.2) (encPair tableCode encRat) encRat :=
  rationalSum_poly.comp (mapWith countedAt_poly (snd tableCode encRat) (fst tableCode encRat))

attribute [local irreducible] through degree

theorem trigger_poly : ComputableInPolyTime
    (fun p : (List Entry × List Entry × ℚ) × Entry =>
      trigger p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair triggerCode entryCode) encBool := by
  have q := fst triggerCode entryCode
  have a := snd triggerCode entryCode
  have t := a.fst'.snd'.fst'
  have d := degree_poly.comp (q.snd'.fst'.prod t)
  exact bool_and' a.snd'.snd'.snd'.fst' (rat_lt'
    (rat_add' (rat_mul' (const 0.734) d) q.snd'.snd') (through_poly.comp (q.fst'.prod t)))
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.trigger_poly
