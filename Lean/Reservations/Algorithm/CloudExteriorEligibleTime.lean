import CloudExteriorEligible
import CloudFlexWalkTime
import CloudKeepHistoryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.Flex.Measure
  Paper.SmallCut Paper.Proposals
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
attribute [local irreducible] encNat encRat encUnary encList encPair encBool
  border Paper.Proposals.crossing Paper.Proposals.minus listedIn omitListed access

theorem linkedAll_time : ComputableInPolyTime (fun p : Rate × Cells => linkedAll p.1 p.2)
    entriesCode encBool := by
  have vk := fst entriesCode nodeCode
  have n := vk.fst'.fst'.fst'
  have missing := filterWith (bool_not.comp listedIn_poly) (n.prod access_poly) vk.snd'
  have bad := bool_not.comp ((listIsEmpty' nodeCode).comp missing)
  exact (listIsEmpty' nodeCode).comp (filterWith bad id' (snd rateCode nodesCode))

attribute [local irreducible] linkedAll
theorem qualifies_time :
    ComputableInPolyTime (fun p : ((Rate × Cells) × Cell) × Cell =>
      qualifies p.1.1.1 p.1.2 p.1.1.2 p.2) (encPair hereCode nodeCode) encBool := by
  have j := fst hereCode nodeCode
  have v := j.fst'.fst'
  have n := v.fst'.fst'
  have K := j.fst'.snd'
  have P := j.snd'
  have U := snd hereCode nodeCode
  have drop := filterWith omitListed_poly (n.prod ((cons nodeCode).comp (U.prod (const [])))) K
  have connected := linkedAll_time.comp (v.prod drop)
  have cap := rat_le' (rat_sub' (border_poly.comp (v.fst'.prod U)) (const 2)) (const Column.y)
  have out := minus_poly.comp (n.prod P)
  have score := crossing_poly.comp ((n.prod v.fst'.snd'.snd').prod (U.prod out))
  exact bool_and' (bool_and' connected cap) (rat_lt' score (const 1))

attribute [local irreducible] qualifies
variable {α : Type} {src : α ↪ List Bool} {v : α → Rate} {P : α → Cell} {K D : α → Cells}
theorem tested_time (hv : ComputableInPolyTime v src rateCode)
    (hd : ComputableInPolyTime D src nodesCode) (hp : ComputableInPolyTime P src nodeCode)
    (hk : ComputableInPolyTime K src nodesCode) :
    ComputableInPolyTime (fun i => tested (v i) (D i) (P i) (K i)) src nodesCode := by
  have n := hv.fst'.fst'
  have root := contains hp (unary_to_binary.comp (unary_sub' n (const 1)))
  have final := filterWith omitListed_poly (n.prod hd) hk
  exact ComputableInPolyTime.ite root (const [])
    (filterWith qualifies_time ((hv.prod hk).prod hp) final)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.tested_time
