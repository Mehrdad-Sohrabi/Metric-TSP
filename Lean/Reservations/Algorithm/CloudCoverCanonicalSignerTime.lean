import CloudCoverCanonicalSigner
import CloudCoverCanonicalBookTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial composition of the occurrence analysis, all three
comparison menus, and the conversion to actual repair decisions. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Fair
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000

open Fair.Search

section
attribute [local irreducible] encUnary encNat encRat encList encPair primary other
  book candidates

theorem decode_poly :
    ComputableInPolyTime (fun p : Grouped × Bits => decode p.1 p.2)
      (encPair groupedEnc nodeCode) decisionsEnc := by
  have p := fst groupedEnc nodeCode
  have z := snd groupedEnc nodeCode
  have i := (snd nodeCode rowTagEnc).fst'.fst'
  have pick := contains (fst nodeCode rowTagEnc) (primary_poly.comp i)
  have dirs := mapWith (snd encBool rowTagEnc).fst'.fst' (const true) (filterWith pick z p.fst')
  have t := contains (fst nodeCode encNat) (other_poly.comp (snd nodeCode encNat))
  have ks := binary_range.comp ((length_list encNat).comp p.snd')
  exact dirs.prod (filterWith t z ks)

attribute [local irreducible] decode

theorem signer_poly {make : Book → Reduction} {f : Second}
    (hp : ProjectionPoly make) (hf : SecondPoly f) :
    SignPoly (signer make f) :=
  mapWith decode_poly (snd pricesEnc groupedEnc) ((candidates_poly hp hf).comp book_poly)

end
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.signer_poly
#print axioms Reservations.Paper.DirectedLP.PhysicalData.signer_correct
