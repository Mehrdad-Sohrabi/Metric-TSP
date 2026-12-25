import CloudFlexRise
import CloudKeepPrimaryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary complexity of accumulated visibility and threshold increments -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime Column Grid
set_option maxHeartbeats 1800000
set_option maxRecDepth 8300

abbrev queryCode := encPair locationInput nodesCode
abbrev clockCode := encPair queryCode nodeCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair adjacent listedIn distinctCells
attribute [local irreducible] pair link border

theorem liveAt_poly : ComputableInPolyTime liveAt locationCode nodesCode := by
  have p := id' (encIn:=locationCode)
  have ht := (ComputableInPolyTime.cons nodeCode).comp (p.fst'.snd'.prod p.snd'.fst')
  exact (ComputableInPolyTime.cons nodeCode).comp (p.fst'.fst'.prod ht)

theorem exposure_poly :
    ComputableInPolyTime (fun x : (Rate × Cells) × Arc => exposure x.1.1 x.1.2 x.2)
      (encPair entriesCode sidesCode) encRat := by
  have v := (fst entriesCode sidesCode).fst'
  have F := (fst entriesCode sidesCode).snd'
  have a := snd entriesCode sidesCode
  have h := listedIn_poly.comp ((v.fst'.fst'.prod F).prod a.snd')
  have on := bool_and' h (adjacent_poly.comp (v.prod a))
  exact ComputableInPolyTime.ite on (pair_poly.comp (v.fst'.prod a)) (link_poly.comp (v.prod a))

attribute [local irreducible] liveAt exposure

theorem clock_poly :
    ComputableInPolyTime (fun x : ((Rate × Location) × Cells) × Cell =>
      clock x.1.1.1 x.1.1.2 x.1.2 x.2)
      clockCode encRat := by
  have h := fst queryCode nodeCode
  have v := h.fst'.fst'
  have U := snd queryCode nodeCode
  have live := liveAt_poly.comp h.fst'.snd'
  have nodes := distinctCells_poly.comp (v.fst'.fst'.prod live)
  have here := (v.prod h.snd').prod U
  have p := fst hereCode nodeCode
  have q := snd hereCode nodeCode
  have val := exposure_poly.comp (p.fst'.prod (p.snd'.prod q))
  exact rat_sub' (border_poly.comp (v.fst'.prod U))
    (rationalSum_poly.comp (mapWith val here nodes))

theorem minPoly {α : Type} {enc : α ↪ List Bool} {f g : α → ℚ}
    (hf : ComputableInPolyTime f enc encRat) (hg : ComputableInPolyTime g enc encRat) :
    ComputableInPolyTime (fun x => min (f x) (g x)) enc encRat := by
  simp only [min_def]
  exact ite_decide (rat_le' hf hg) hf hg

theorem maxPoly {α : Type} {enc : α ↪ List Bool} {f g : α → ℚ}
    (hf : ComputableInPolyTime f enc encRat) (hg : ComputableInPolyTime g enc encRat) :
    ComputableInPolyTime (fun x => max (f x) (g x)) enc encRat := by
  simp only [max_def]
  exact ite_decide (rat_le' hf hg) hg hf

theorem threshold_poly : ComputableInPolyTime threshold encRat encRat :=
  minPoly id' (rat_mul' (const scQ) (rat_sub' (const 1) id'))

attribute [local irreducible] clock threshold

theorem increment_poly :
    ComputableInPolyTime (fun x : ((Rate × Location) × Cells) × Cell =>
      increment x.1.1.1 x.1.1.2 x.1.2 x.2)
      clockCode encRat := by
  have p := (fst queryCode nodeCode).fst'
  have u := snd queryCode nodeCode
  have a := link_poly.comp (p.fst'.prod (p.snd'.fst'.fst'.prod u))
  have b := link_poly.comp (p.fst'.prod (p.snd'.fst'.snd'.prod u))
  have t := threshold_poly.comp clock_poly
  have d := threshold_poly.comp (rat_add' clock_poly (rat_add' a b))
  exact maxPoly (const 0) (rat_sub' d t)

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.increment_poly
