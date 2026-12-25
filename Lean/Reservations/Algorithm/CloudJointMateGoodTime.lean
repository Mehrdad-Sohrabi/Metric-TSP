import CloudJointMateGood
import CloudJointMateJoinedTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Cost of checking the reserve criterion -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 10700

section
attribute [local irreducible] encPair encRat encNat encUnary encList encBool
  joined residual Measure.pair

theorem exterior_poly :
    ComputableInPolyTime (fun p : ℕ × Cell => exterior p.1 p.2)
      (encPair encUnary nodeCode) nodeCode :=
  filterWith (bool_not.comp (contains (fst nodeCode encNat) (snd nodeCode encNat)))
    (snd encUnary nodeCode) (binary_range.comp (fst encUnary nodeCode))

theorem occupied_poly :
    ComputableInPolyTime (fun p : ℕ × Cell => stillOccupied p.1 p.2)
      (encPair encUnary nodeCode) encBool := by
  have seen := filterWith (contains (fst nodeCode encNat) (snd nodeCode encNat))
    (snd encUnary nodeCode) (binary_range.comp (fst encUnary nodeCode))
  exact bool_not.comp ((listIsEmpty' encNat).comp seen)

attribute [local irreducible] exterior stillOccupied

theorem escaped_poly :
    ComputableInPolyTime (fun p : (Due.Trial × Due.Zone) × Cell => escaped p.1.1 p.1.2 p.2)
      zoneProbe encRat := by
  have b := fst zoneInput nodeCode
  have v := b.fst'.fst'.fst'.fst'
  have out := exterior_poly.comp (v.fst'.prod b.snd'.snd')
  exact Measure.pair_poly.comp (v.prod ((snd zoneInput nodeCode).prod out))

attribute [local irreducible] escaped

theorem good_poly :
    ComputableInPolyTime (fun p : (Due.Trial × Due.Zone) × Cell => good p.1.1 p.1.2 p.2)
      zoneProbe encBool := by
  have b := fst zoneInput nodeCode
  have r := residual_poly.comp (b.snd'.prod (snd zoneInput nodeCode))
  have nonempty := occupied_poly.comp (b.fst'.fst'.fst'.fst'.fst'.prod r)
  exact bool_and' (rat_le' escaped_poly (const 0.790)) (bool_and' nonempty joined_poly)

end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.good_spec
#print axioms Reservations.Paper.Cable.Mate.good_poly
