import CloudWallActivate
import CloudFlexInputTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Cost of the active and admission predicates. -/
namespace Reservations.Paper.Proposals.Site
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
abbrev Gate := PolicyInput × Cells × Cell
abbrev gateCode := encPair policyCode (encPair nodesCode nodeCode)

section
attribute [local irreducible] encNat encRat encUnary encList encPair atWall routeOf seed
  Flex.omitted blocks

theorem admitted_poly :
    ComputableInPolyTime
      (fun p : Gate × InputRow =>
        admitted p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair gateCode inputRowCode) encBool := by
  have p := fst gateCode inputRowCode
  have q := snd gateCode inputRowCode
  have n := p.fst'.fst'.fst'
  have r := p.fst'.fst'.snd'
  have z := p.fst'.snd'.snd'
  have src := q.fst'.snd'
  have b := Flex.omitted_poly.comp ((n.prod p.snd'.snd').prod z)
  have a := Flex.omitted_poly.comp ((n.prod src).prod z)
  have y := Flex.omitted_poly.comp ((n.prod src).prod p.snd'.fst')
  exact bool_not.comp (bool_and' b
    (bool_and' a (bool_or' (contains src r) (bool_not.comp y))))

theorem arrived_poly :
    ComputableInPolyTime
      (fun p : Gate × InputRow =>
        arrived p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair gateCode inputRowCode) encBool := by
  have p := fst gateCode inputRowCode
  have q := snd gateCode inputRowCode
  have n := p.fst'.fst'.fst'
  have d := p.snd'.snd'
  have s := seed_poly.comp (p.fst'.prod q)
  have a := atWall_poly.comp ((n.prod d).prod (routeOf_poly.comp (n.prod s)))
  have b := filterWith blocks_poly (n.prod (d.prod q.fst'.fst')) p.snd'.fst'
  exact bool_and' a ((listIsEmpty' nodeCode).comp b)

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.admitted_poly
#print axioms Reservations.Paper.Proposals.Site.arrived_poly
