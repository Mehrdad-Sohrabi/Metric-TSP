import CloudKeepMinimum
import CloudKeepPortionTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary cost of finding a cheapest label in the common input order -/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime MetricTSP SmallCut
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

abbrev priceCode := encPair encUnary ratListEnc
abbrev marketCode := encPair priceCode sidesCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair edgeEntry edgePairs

theorem contactList_poly : ComputableInPolyTime contactList marketCode (encList positionCode) := by
  have x := fst priceCode sidesCode
  have e := snd priceCode sidesCode
  exact filterWith acrossRow_poly ((const (0:ℚ)).prod e) (SmallCut.pairs_poly.comp x.fst')

theorem beats_poly :
    ComputableInPolyTime (fun p : (Market × Ordered) × Ordered => beats p.1.1 p.1.2 p.2)
      (encPair (encPair marketCode positionCode) positionCode) encBool := by
  have x := fst (encPair marketCode positionCode) positionCode
  have a := x.fst'.fst'
  have e := snd (encPair marketCode positionCode) positionCode
  have u := SmallCut.edge_poly a.fst' a.snd' x.snd'.fst' x.snd'.snd'
  have v := SmallCut.edge_poly a.fst' a.snd' e.fst' e.snd'
  exact rat_lt' v u

theorem bottom_poly :
    ComputableInPolyTime (fun p : Market × Ordered => bottom p.1 p.2)
      (encPair marketCode positionCode) encBool :=
  (listIsEmpty' positionCode).comp (filterWith beats_poly id'
    (contactList_poly.comp (fst marketCode positionCode)))

theorem minimum_poly : ComputableInPolyTime minimum marketCode positionCode :=
  listHeadDWithInput (filterWith bottom_poly id' contactList_poly) (const (0,0))

attribute [local irreducible] contactList beats bottom minimum

theorem endpoint_poly :
    ComputableInPolyTime (fun p : (ℕ × List ℚ) × Route => endpoint p.1.1 p.1.2 p.2)
      (encPair priceCode routeCode) encNat := by
  have q := snd priceCode routeCode
  have m := minimum_poly.comp ((fst priceCode routeCode).prod q.fst')
  have a := unary_to_binary.comp m.fst'
  have b := unary_to_binary.comp m.snd'
  exact ComputableInPolyTime.ite (contains q.fst'.fst' a) a b

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.endpoint_poly
