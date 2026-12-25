import CloudFlexBVisible
import CloudFlexWalkContribTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary complexity of deciding heavy and inside links -/
namespace Reservations.Paper.Basis
open Flex Flex.Measure Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 700000
set_option maxRecDepth 9000

section
attribute [local irreducible] encNat encRat encUnary encList encPair Measure.adjacent listedIn equalCity
attribute [local irreducible] protectedAt contributors distinctCells loss avoids

theorem failed_poly :
    ComputableInPolyTime (fun p : ((Rate × Cells) × Cell) × Cell =>
      failed p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair hereCode nodeCode) encBool := by
  have p := fst hereCode nodeCode
  have v := p.fst'.fst'
  have a := p.snd'.prod (snd hereCode nodeCode)
  have edge := Measure.adjacent_poly.comp (v.prod a)
  have good := protectedAt_poly.comp ((p.fst'.prod p.fst'.snd').prod a)
  exact bool_and' edge (bool_not.comp good)

attribute [local irreducible] failed

theorem passes_poly :
    ComputableInPolyTime (fun p : (Rate × Cells) × Arc => passes p.1.1 p.1.2 p.2)
      (encPair entriesCode sidesCode) encBool := by
  have h := fst entriesCode sidesCode
  have a := snd entriesCode sidesCode
  have v := h.fst'
  have k := avoids_poly.comp ((v.fst'.fst'.prod a.snd').prod h.snd')
  have bad := seesWith failed_poly ((v.prod k).prod a.fst') k
  exact bool_and' (Measure.adjacent_poly.comp (v.prod a)) (bool_not.comp bad)

attribute [local irreducible] passes

theorem targets_poly :
    ComputableInPolyTime (fun p : (Rate × Cells) × Cell => targets p.1.1 p.1.2 p.2)
      hereCode nodesCode := by
  have r := fst hereCode nodeCode
  have b := snd hereCode nodeCode
  have test := passes_poly.comp (r.fst'.prod (r.snd'.prod b))
  exact filterWith test id' (fst entriesCode nodeCode).snd'

attribute [local irreducible] targets

theorem ordinary_poly :
    ComputableInPolyTime (fun p : History × Cell => ordinary p.1 p.2)
      (encPair historyCode nodeCode) encBool := by
  have h := fst historyCode nodeCode
  have u := snd historyCode nodeCode
  have n := h.fst'.fst'.fst'.fst'
  have valid := listedIn_poly.comp ((n.prod (contributors_poly.comp h)).prod u)
  have charge := loss_poly.comp (h.fst'.prod u)
  have cells := distinctCells_poly.comp (n.prod (targets_poly.comp (h.fst'.prod u)))
  have deg := (length_list nodeCode).comp cells
  exact bool_and' valid (bool_and' (rat_le' charge (const Column.theta)) (deg.beq (const 2)))

attribute [local irreducible] ordinary

theorem candidate_poly :
    ComputableInPolyTime (fun p : History × Arc => candidate p.1 p.2)
      (encPair historyCode sidesCode) encBool := by
  have h := fst historyCode sidesCode
  have a := snd historyCode sidesCode
  exact bool_and' (ordinary_poly.comp (h.prod a.fst')) (passes_poly.comp (h.fst'.prod a))

attribute [local irreducible] candidate

theorem heavy_poly :
    ComputableInPolyTime (fun p : History × Arc => heavy p.1 p.2)
      (encPair historyCode sidesCode) encBool := by
  have h := fst historyCode sidesCode
  have a := snd historyCode sidesCode
  exact bool_or' candidate_poly (candidate_poly.comp (h.prod (a.snd'.prod a.fst')))

attribute [local irreducible] heavy

theorem inside_poly :
    ComputableInPolyTime (fun p : History × Arc => inside p.1 p.2)
      (encPair historyCode sidesCode) encBool := by
  have h := fst historyCode sidesCode
  have a := snd historyCode sidesCode
  exact bool_and' heavy_poly (bool_and' (ordinary_poly.comp (h.prod a.fst'))
    (ordinary_poly.comp (h.prod a.snd')))

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.inside_poly

