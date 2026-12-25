import CloudJointMateJoined
import CloudWallWindowTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time bound for the all-pairs connectivity check -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 10700


abbrev zoneInput := encPair Due.trialCode Due.zoneCode
abbrev zoneProbe := encPair zoneInput nodeCode
abbrev networkCode := encPair PathBoard.dataCode nodeCode
abbrev isolatedCode := encPair networkCode encNat

section
attribute [local irreducible] encPair encRat encNat encUnary encList encBool
  Due.limit PathBoard.search available

theorem restricted_poly :
    ComputableInPolyTime (fun p : (Due.Trial × Due.Zone) × Cell => restricted p.1.1 p.1.2 p.2)
      zoneProbe linksCode := by
  have b := (fst zoneInput nodeCode).fst'
  have z := (fst zoneInput nodeCode).snd'
  have U := snd zoneInput nodeCode
  have job := z.fst'.prod (z.snd'.prod U)
  have q := Due.limit_poly.comp (z.fst'.prod b.snd')
  exact available_poly.comp ((b.fst'.fst'.prod job).prod q)

theorem outside_poly :
    ComputableInPolyTime (fun p : ((ℕ × Rows) × Cell) × ℕ =>
      outside p.1.1.1 p.1.1.2 p.1.2 p.2) isolatedCode encBool := by
  have y := fst isolatedCode encNat
  have k := snd isolatedCode encNat
  have sees := PathBoard.search_poly.comp (y.fst'.fst'.prod y.snd')
  have gone := bool_and' (contains y.fst'.snd' k) (bool_not.comp (contains sees k))
  have terms := filterWith gone id'
    (binary_range.comp (fst networkCode encNat).fst'.fst')
  exact bool_not.comp ((listIsEmpty' encNat).comp terms)

attribute [local irreducible] outside

theorem spans_poly :
    ComputableInPolyTime (fun p : (ℕ × Rows) × Cell => spans p.1.1 p.1.2 p.2)
      networkCode encBool := by
  have present := contains (fst networkCode encNat).snd' (snd networkCode encNat)
  have tests := filterWith (bool_and' present outside_poly) id'
    (binary_range.comp (fst PathBoard.dataCode nodeCode).fst')
  exact (listIsEmpty' encNat).comp tests

theorem residual_poly :
    ComputableInPolyTime (fun p : Due.Zone × Cell => residual p.1 p.2)
      (encPair Due.zoneCode nodeCode) nodeCode :=
  filterWith (bool_not.comp (contains (fst nodeCode encNat) (snd nodeCode encNat)))
    (snd Due.zoneCode nodeCode) (fst Due.zoneCode nodeCode).snd'

attribute [local irreducible] residual restricted spans

theorem joined_poly :
    ComputableInPolyTime (fun p : (Due.Trial × Due.Zone) × Cell => joined p.1.1 p.1.2 p.2)
      zoneProbe encBool := by
  have b := fst zoneInput nodeCode
  have n := b.fst'.fst'.fst'.fst'.fst'
  have R := residual_poly.comp (b.snd'.prod (snd zoneInput nodeCode))
  exact spans_poly.comp ((n.prod restricted_poly).prod R)

end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.joined_poly
