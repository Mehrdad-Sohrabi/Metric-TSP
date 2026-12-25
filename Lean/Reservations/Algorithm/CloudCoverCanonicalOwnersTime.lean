import CloudCoverCanonicalOwners
import CloudCoverCanonicalHooksTime
import CloudCoverFairTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Paper.DirectedLP.PhysicalData
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Fair
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000

section
attribute [local irreducible] encUnary encNat encList encPair form xorBits plant mate width
  leftRows full

theorem paired_poly :
    ComputableInPolyTime (fun p : Sheet × LinkedRow => paired p.1 p.2)
      alongEnc nodeCode := by
  have s := fst sheetEnc rowTagEnc
  have v := s.fst'.prod (snd sheetEnc rowTagEnc)
  have l := form_poly.comp (s.prod (plant_poly.comp v))
  have r := form_poly.comp (s.prod (mate_poly.comp v))
  exact xorBits_poly.comp (((width_poly.comp s).prod l).prod r)

attribute [local irreducible] paired

theorem accept_poly :
    ComputableInPolyTime (fun p : Sheet × LinkedRow => accept p.1 p.2)
      alongEnc encBool := by
  have s := fst sheetEnc rowTagEnc
  have p := fst alongEnc wireEnc
  have bad := beq (form_poly.comp (p.fst'.prod (snd alongEnc wireEnc))) (paired_poly.comp p)
  have a := anyWith bad id' (full_poly.comp s)
  have q := fst alongEnc rowTagEnc
  have t := snd alongEnc rowTagEnc
  have low := binary_lt' t.fst'.fst' q.snd'.fst'.fst'
  have eq := beq (paired_poly.comp (q.fst'.prod t)) (paired_poly.comp q)
  have b := anyWith (bool_and' low eq) id' (lefts_poly.comp s.snd')
  exact bool_and' (bool_not.comp a) (bool_not.comp b)

attribute [local irreducible] accept

theorem owners_poly : ComputableInPolyTime owners sheetEnc (encList rowTagEnc) :=
  filterWith accept_poly id' (lefts_poly.comp (snd encUnary groupedEnc))

end
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.owners_poly
