import CloudJointDistrict
import CloudKeepEdgeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for computing quotient classes and purchases -/
namespace Reservations.Paper.Cable.Market
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1700000
set_option maxRecDepth 8200

abbrev graphCode := encPair nodeCode linksCode
abbrev districtCode := encPair localCode graphCode
abbrev pointCode := encPair districtCode encNat

section
attribute [local irreducible] encBits encRat encNat encUnary encList encPair

theorem vertices_poly : ComputableInPolyTime vertices encUnary nodesCode := by
  have blank : ComputableInPolyTime (fun _ : ℕ => ([] : City)) encUnary nodeCode := const []
  exact (ComputableInPolyTime.map blank).comp range

theorem cluster_poly :
    ComputableInPolyTime (fun p : District × ℕ => cluster p.1 p.2)
      pointCode nodeCode := by
  have d := fst districtCode encNat
  have i := snd districtCode encNat
  have n := d.fst'.fst'.fst'
  have tree := (vertices_poly.comp n).prod d.snd'.snd'
  have seen := layer_poly.comp (tree.prod (i.prod i))
  have test := contains (fst nodeCode encNat) (snd nodeCode encNat)
  exact (filterWith test seen d.snd'.fst').of_enc_eq fun p => by
    simp [cluster,vertices]

theorem touched_poly :
    ComputableInPolyTime (fun p : Survey × City => touched p.1 p.2)
      studyCode encBool := by
  have s := fst localCode nodeCode
  have r := snd localCode nodeCode
  have left := prices_poly.comp
    (s.fst'.prod (s.snd'.fst'.prod (s.snd'.snd'.fst'.prod r)))
  have right := prices_poly.comp
    (s.fst'.prod (s.snd'.fst'.prod (s.snd'.snd'.snd'.prod r)))
  have no := listIsEmpty' quoteCode
  exact bool_or' (bool_not.comp (no.comp left)) (bool_not.comp (no.comp right))

attribute [local irreducible] cluster touched

theorem raw_poly : ComputableInPolyTime rawClasses districtCode nodesCode := by
  have s := fst localCode graphCode
  have candidates := mapWith cluster_poly id' (binary_range.comp s.fst'.fst')
  exact filterWith touched_poly s candidates

theorem norm_poly :
    ComputableInPolyTime (fun p : ℕ × City => norm p.1 p.2)
      (encPair encUnary nodeCode) nodeCode := by
  have test := contains (fst nodeCode encNat) (snd nodeCode encNat)
  exact filterWith test (snd encUnary nodeCode) (binary_range.comp (fst encUnary nodeCode))

theorem district_poly : ComputableInPolyTime district districtCode supplyCode := by
  have s := fst localCode graphCode
  have n := s.fst'.fst'
  have rows := distinctCells_poly.comp (n.prod raw_poly)
  exact s.prod (mapWith norm_poly n rows)

theorem purchaseIn_poly : ComputableInPolyTime purchaseIn districtCode saleCode :=
  orderFrom_poly.comp district_poly

end
end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.purchaseIn_poly
