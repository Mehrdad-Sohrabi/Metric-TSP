import CloudJointMachine
import CloudFlexTreeTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial running time of the cable scan

All vertices in the input rows are binary indices. The traversal
bound is the length of the vertex list, regardless of the supplied
indices. Thus malformed rows cannot force a long traversal. -/
namespace Reservations.Paper.Cable
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000

abbrev stageCode := encList linksCode
abbrev jobCode := encPair treeCode stageCode
abbrev comparisonCode := encPair stageCode indexCode
abbrev linkJobCode := encPair jobCode indexCode

section
attribute [local irreducible] encUnary encNat encList encPair

theorem tie_poly : ComputableInPolyTime tie indexCode encNat := by
  have hx := fst encNat encNat
  have hy := snd encNat encNat
  have xx := binary_mul.comp (hx.prod hx)
  have yy := binary_mul.comp (hy.prod hy)
  exact ite' (binary_lt' hx hy) (binary_add' yy hx)
    (ite' (binary_lt' hy hx) (binary_add' xx hy) (binary_add' (binary_add' xx hx) hx))

theorem absent_poly : ComputableInPolyTime (fun p : Stages × Index => absent p.1 p.2)
    comparisonCode encNat := by
  have he := fst indexCode linksCode
  have hl := snd indexCode linksCode
  have pred := bool_not.comp (contains hl he)
  have src := fst stageCode indexCode
  have e := snd stageCode indexCode
  exact unary_to_binary.comp ((length_list linksCode).comp (filterWith pred e src))

attribute [local irreducible] tie absent

theorem lower_poly : ComputableInPolyTime
    (fun p : (Stages × Index) × Index => lower p.1.1 p.1.2 p.2)
    (encPair comparisonCode indexCode) encBool := by
  have h := fst comparisonCode indexCode
  have f := snd comparisonCode indexCode
  have a := absent_poly.comp (h.fst'.prod f)
  have b := absent_poly.comp h
  exact bool_or' (binary_lt' a b) (bool_and' (decide_eq' a b)
    (binary_lt' (tie_poly.comp f) (tie_poly.comp h.snd')))

attribute [local irreducible] lower

theorem earlier_poly : ComputableInPolyTime
    (fun p : Job × Index => earlier p.1 p.2) linkJobCode treeCode := by
  have h := fst jobCode indexCode
  have e := snd jobCode indexCode
  exact h.fst'.fst'.prod (filterWith lower_poly (h.snd'.prod e) h.fst'.snd')

attribute [local irreducible] earlier

theorem takeEdge_poly : ComputableInPolyTime
    (fun p : Job × Index => takeEdge p.1 p.2) linkJobCode encBool := by
  have e := snd jobCode indexCode
  have src := e.fst'
  have v := layer_poly.comp (earlier_poly.prod (src.prod src))
  exact bool_not.comp (contains v e.snd')

attribute [local irreducible] takeEdge

theorem select_poly : ComputableInPolyTime select jobCode linksCode :=
  filterWith takeEdge_poly id' (fst treeCode stageCode).snd'

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.select_poly
