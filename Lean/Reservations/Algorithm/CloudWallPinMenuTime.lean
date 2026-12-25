import CloudWallPinMenu
import CloudJointMateGoodTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Time bounds for the eligible anchors. -/
namespace Reservations.Paper.Due
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1300000
set_option maxRecDepth 11800

abbrev trialZoneCode := encPair trialCode zoneCode
abbrev pinMenuCode := encPair trialZoneCode (encPair tableCode tableCode)
abbrev pinTestCode := encPair pinMenuCode entryCode
abbrev menuArgsCode := encPair (encPair trialCode tableCode) (encPair zoneCode encRat)
abbrev sharesCode := encPair (encPair encUnary entryCode) entryCode

section
attribute [local irreducible] encPair encList encRat encNat encBool encUnary
attribute [local irreducible] area spokes equalCity Mate.good

theorem timely_poly : ComputableInPolyTime
    (fun p : ℚ × Entry => timely p.1 p.2) creditCode encBool :=
  rat_le' (snd encRat entryCode).fst'.snd'.fst' (fst encRat entryCode)

attribute [local irreducible] timely

theorem menu_poly : ComputableInPolyTime
    (fun p : (Trial × List Entry) × Zone × ℚ => menu p.1.1 p.1.2 p.2.1 p.2.2)
      menuArgsCode pinMenuCode := by
  have p := id' (encIn:=menuArgsCode)
  have b := p.fst'.fst'
  have n := b.fst'.fst'.fst'.fst'
  have z := p.snd'.fst'
  have r := p.snd'.snd'
  have x := (n.prod p.fst'.snd').prod z
  exact (b.prod z).prod ((filterWith timely_poly r (area_poly.comp x)).prod
    (filterWith timely_poly r (spokes_poly.comp x)))

theorem shares_poly : ComputableInPolyTime
    (fun p : (ℕ × Entry) × Entry => shares p.1.1 p.1.2 p.2) sharesCode encBool := by
  have q := id' (encIn:=sharesCode)
  exact equalCity_poly.comp ((q.fst'.fst'.prod q.fst'.snd'.snd'.fst'.fst').prod
    q.snd'.snd'.fst'.fst')

attribute [local irreducible] shares

theorem unclaimed_poly : ComputableInPolyTime
    (fun p : PinMenu × Entry => unclaimed p.1 p.2) pinTestCode encBool := by
  have p := id' (encIn:=pinTestCode)
  have n := p.fst'.fst'.fst'.fst'.fst'.fst'.fst'
  exact (listIsEmpty' entryCode).comp (filterWith shares_poly (n.prod p.snd') p.fst'.snd'.snd')

theorem hasOther_poly : ComputableInPolyTime
    (fun p : PinMenu × Entry => hasOther p.1 p.2) pinTestCode encBool := by
  have p := id' (encIn:=pinTestCode)
  have n := p.fst'.fst'.fst'.fst'.fst'.fst'.fst'
  have es := filterWith (bool_not.comp shares_poly) (n.prod p.snd') p.fst'.snd'.fst'
  exact bool_not.comp ((listIsEmpty' entryCode).comp es)

attribute [local irreducible] unclaimed hasOther

theorem canPin_poly : ComputableInPolyTime
    (fun p : PinMenu × Entry => canPin p.1 p.2) pinTestCode encBool := by
  have p := id' (encIn:=pinTestCode)
  have ok := Mate.good_poly.comp (p.fst'.fst'.prod p.snd'.snd'.fst'.fst')
  have one := decide_eq' ((length_list entryCode).comp p.fst'.snd'.snd') (const 1)
  exact bool_and' ok (bool_or' unclaimed_poly (bool_and' one hasOther_poly))

theorem eligiblePins_poly : ComputableInPolyTime eligiblePins pinMenuCode tableCode :=
  filterWith canPin_poly id' (id' (encIn:=pinMenuCode)).snd'.fst'
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.eligiblePins_poly
