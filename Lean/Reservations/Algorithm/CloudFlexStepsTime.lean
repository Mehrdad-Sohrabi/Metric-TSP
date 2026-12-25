import CloudFlexSteps
import CloudFlexRouteTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Cost of tracing all the free routes

Every trace step emits a sublist of the city range. Neither duplicate
transitions nor malformed binary labels can cause exponential growth.
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1200000

abbrev stepsCode := encList sidesCode
abbrev seedCode := encPair sidesCode (encPair stepsCode partsCode)
abbrev seedsCode := encList seedCode
abbrev moveCode := encPair (encPair encUnary stepsCode) nodeCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem follows_poly : ComputableInPolyTime
    (fun p : ((ℕ × Cell) × ℕ) × Cell × Cell => follows p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair inclusionCode encNat) sidesCode) encBool := by
  have h := fst (encPair inclusionCode encNat) sidesCode
  have hp := snd (encPair inclusionCode encNat) sidesCode
  exact bool_and' (equalCity_poly.comp (h.fst'.prod hp.fst')) (contains hp.snd' h.snd')

theorem move_poly : ComputableInPolyTime
    (fun p : (ℕ × Transitions) × Cell => move p.1.1 p.1.2 p.2)
    moveCode nodeCode := by
  have hp := fst moveCode encNat
  have hi := snd moveCode encNat
  have ha := (hp.fst'.fst'.prod hp.snd').prod hi
  have hseen := filterWith follows_poly ha hp.fst'.snd'
  have htest := bool_not.comp ((listIsEmpty' sidesCode).comp hseen)
  have hn := (fst (encPair encUnary stepsCode) nodeCode).fst'
  exact filterWith htest id' (binary_range.comp hn)

attribute [local irreducible] move

theorem traceStep_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × Transitions) × Cell) × ℕ => (move p.1.1.1 p.1.1.2)^[p.2] p.1.2)
      (encPair moveCode encUnary) nodeCode := by
  let e := encPair moveCode encUnary
  have ht := fst moveCode encUnary
  have hr := snd moveCode encUnary
  have hp := fst e nodeCode
  have hs := move_poly.comp (hp.fst'.fst'.prod (snd e nodeCode))
  refine iterateWithInput_of_bounded_growth
    (step:=fun p : ((ℕ × Transitions) × Cell) × ℕ => move p.1.1.1 p.1.1.2)
    hr ht.snd' hs (growth:=fun p => (nodeCode (List.range p.1.1.1)).length)
    ⟨(binary_range.comp ht.fst'.fst').polyBounded_length,fun p us => ?_⟩
  unfold move
  exact (length_encList_sublist encNat List.filter_sublist).trans (Nat.le_add_left _ _)

theorem walkRoute_poly :
    ComputableInPolyTime
      (fun p : (ℕ × Transitions) × Cell => walkRoute p.1.1 p.1.2 p.2)
      moveCode nodesCode := by
  have hn := (fst (encPair encUnary stepsCode) nodeCode).fst'
  exact mapWith traceStep_poly id' (range.comp (unary_add' hn (const 1)))

attribute [local irreducible] walkRoute

theorem routeOf_poly :
    ComputableInPolyTime (fun p : ℕ × RouteSeed => routeOf p.1 p.2)
      (encPair encUnary seedCode) routeCode := by
  have hn := fst encUnary seedCode
  have hp := snd encUnary seedCode
  have hroute := walkRoute_poly.comp ((hn.prod hp.snd'.fst').prod hp.fst'.fst')
  exact hp.fst'.prod (hroute.prod hp.snd'.snd')

theorem routes_poly :
    ComputableInPolyTime (fun p : ℕ × List RouteSeed => routes p.1 p.2)
      (encPair encUnary seedsCode) routesCode :=
  mapWith routeOf_poly (fst encUnary seedsCode) (snd encUnary seedsCode)
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.routes_poly
