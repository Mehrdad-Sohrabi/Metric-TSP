import CloudFlexWalk
import CloudKeepPrimaryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for reachability in a specified set of cells -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1850000
set_option maxRecDepth 8500

section
attribute [local irreducible] encNat encRat encUnary encList encPair adjacent listedIn

theorem joined_poly :
    ComputableInPolyTime (fun p : (Rate × Cells) × Cell => joined p.1.1 p.1.2 p.2)
      hereCode encBool := by
  have v := (fst entriesCode nodeCode).fst'
  have x := (fst entriesCode nodeCode).snd'
  have u := snd entriesCode nodeCode
  have h := listedIn_poly.comp ((v.fst'.fst'.prod x).prod u)
  have r := fst (encPair rateCode nodeCode) nodeCode
  have y := snd (encPair rateCode nodeCode) nodeCode
  have z := adjacent_poly.comp (r.fst'.prod (y.prod r.snd'))
  have adj := filterWith z (v.prod u) x
  exact bool_or' h (bool_not.comp ((listIsEmpty' nodeCode).comp adj))

attribute [local irreducible] joined

theorem expand_poly :
    ComputableInPolyTime (fun p : ((Rate × Cells) × Cell) × Cells => expand p.1.1.1 p.1.1.2 p.2)
      (encPair hereCode nodesCode) nodesCode := by
  have vk := (fst hereCode nodesCode).fst'
  have l := snd hereCode nodesCode
  exact filterWith joined_poly (vk.fst'.prod l) vk.snd'

attribute [local irreducible] expand

theorem access_poly :
    ComputableInPolyTime (fun p : (Rate × Cells) × Cell => access p.1.1 p.1.2 p.2)
      hereCode nodesCode := by
  have hK := (fst entriesCode nodeCode).snd'
  have hn := (length_list nodeCode).comp hK
  have hi := (ComputableInPolyTime.cons nodeCode).comp ((snd entriesCode nodeCode).prod (const []))
  refine iterateWithInput_of_bounded_growth (step:=fun p : (Rate × Cells) × Cell => expand p.1.1 p.1.2)
    hn hi expand_poly (growth:=fun p => (nodesCode p.1.2).length)
    ⟨hK.polyBounded_length,fun p us => ?_⟩
  unfold expand
  exact (length_encList_sublist nodeCode List.filter_sublist).trans (Nat.le_add_left _ _)

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.access_poly
