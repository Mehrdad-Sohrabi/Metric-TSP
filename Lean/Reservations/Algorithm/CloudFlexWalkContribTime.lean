import CloudFlexWalkContrib
import CloudFlexWalkGuardTime
import CloudKeepMarginsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary complexity of computing all contributing children -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1850000
set_option maxRecDepth 9000

abbrev historyCode := encPair entriesCode (encList locationCode)

section
attribute [local irreducible] encNat encRat encUnary encList encPair adjacent listedIn equalCity
attribute [local irreducible] protectedAt safeStep border loss

theorem neighbor_poly :
    ComputableInPolyTime (fun p : (Rate × Arc) × Cell => neighbor p.1.1 p.1.2 p.2)
      (encPair arcCode nodeCode) encBool := by
  have p := fst arcCode nodeCode
  have v := p.fst'
  have b := snd arcCode nodeCode
  have same := equalCity_poly.comp ((v.fst'.fst'.prod b).prod p.snd'.snd')
  have edge := adjacent_poly.comp (v.prod (p.snd'.fst'.prod b))
  exact bool_and' (bool_not.comp same) edge

attribute [local irreducible] neighbor

theorem anchor_poly :
    ComputableInPolyTime (fun p : History × Arc => anchor p.1 p.2)
      (encPair historyCode sidesCode) encBool := by
  have h := fst historyCode sidesCode
  have a := snd historyCode sidesCode
  have F := h.fst'.snd'
  have k := h.fst'.fst'.prod a
  have other := seesWith neighbor_poly k F
  have last := protectedAt_poly.comp ((h.fst'.prod F).prod a)
  have lost := seesWith (bool_not.comp safeStep_poly) k h.snd'
  exact bool_and' (adjacent_poly.comp k) (bool_and' other
    (bool_and' last (bool_not.comp lost)))

attribute [local irreducible] anchor

theorem counted_poly :
    ComputableInPolyTime (fun p : History × Cell => counted p.1 p.2)
      (encPair historyCode nodeCode) encBool := by
  have h := fst historyCode nodeCode
  have u := snd historyCode nodeCode
  have cut := border_poly.comp (h.fst'.fst'.fst'.prod u)
  have charge := loss_poly.comp (h.fst'.prod u)
  have r := fst (encPair historyCode nodeCode) nodeCode
  have b := snd (encPair historyCode nodeCode) nodeCode
  have adj := anchor_poly.comp (r.fst'.prod (r.snd'.prod b))
  have ok := seesWith adj id' h.fst'.snd'
  exact bool_and' (rat_le' (rat_sub' cut (const 2)) (const Column.y))
    (bool_and' (rat_lt' charge (const 1)) ok)

attribute [local irreducible] counted

theorem contributors_poly : ComputableInPolyTime contributors historyCode nodesCode :=
  filterWith counted_poly id' (id' (encIn:=historyCode)).fst'.snd'

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.contributors_poly
