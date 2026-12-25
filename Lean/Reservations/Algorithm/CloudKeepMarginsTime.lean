import CloudKeepPrimaryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Polynomial execution of residual and deficit comparisons -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime Column
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

section
attribute [local irreducible] encUnary encNat encRat encList encPair adjacent listedIn distinctCells
attribute [local irreducible] pair above link border

theorem up_poly :
    ComputableInPolyTime (fun x : (Rate × Cells) × Cell => up x.1.1 x.1.2 x.2)
      hereCode encRat := by
  have a := fst entriesCode nodeCode
  have here := a.fst'.prod (snd entriesCode nodeCode)
  have nodes := distinctCells_poly.comp (a.fst'.fst'.fst'.prod a.snd')
  have p := fst (encPair rateCode nodeCode) nodeCode
  have q := snd (encPair rateCode nodeCode) nodeCode
  have charge := above_poly.comp (p.fst'.prod (p.snd'.prod q))
  exact rationalSum_poly.comp (mapWith charge here nodes)

theorem charged_poly : ComputableInPolyTime (fun p : Rate × Arc => charged p.1 p.2)
    arcCode encRat :=
  ComputableInPolyTime.ite adjacent_poly
    (pair_poly.comp ((fst rateCode sidesCode).fst'.prod (snd rateCode sidesCode))) (const 0)

theorem loss_poly :
    ComputableInPolyTime (fun x : (Rate × Cells) × Cell => loss x.1.1 x.1.2 x.2)
      hereCode encRat := by
  have a := fst entriesCode nodeCode
  have here := a.fst'.prod (snd entriesCode nodeCode)
  have nodes := distinctCells_poly.comp (a.fst'.fst'.fst'.prod a.snd')
  have p := fst (encPair rateCode nodeCode) nodeCode
  have q := snd (encPair rateCode nodeCode) nodeCode
  have charge := charged_poly.comp (p.fst'.prod (p.snd'.prod q))
  have b := border_poly.comp (a.fst'.fst'.prod (snd entriesCode nodeCode))
  exact rat_sub' b (rationalSum_poly.comp (mapWith charge here nodes))

theorem deficit_poly :
    ComputableInPolyTime (fun x : Rate × Cells => deficit x.1 x.2)
      entriesCode encBool := by
  have v := fst rateCode nodesCode
  have l := distinctCells_poly.comp (v.fst'.fst'.prod (snd rateCode nodesCode))
  exact rat_lt' (const 2) (rationalSum_poly.comp (mapWith loss_poly id' l))

theorem suitable_poly :
    ComputableInPolyTime (fun x : (Rate × ℚ) × Arc => suitable x.1.1 x.1.2 x.2)
      (encPair capCode sidesCode) encBool := by
  have b := fst capCode sidesCode
  have p := b.fst'.prod (snd capCode sidesCode)
  have fee := rat_sub' (const (1 - fH:ℚ)) b.snd'
  exact bool_and' (adjacent_poly.comp p) (rat_le' fee (link_poly.comp p))

theorem offers_poly :
    ComputableInPolyTime (fun x : ((Rate × Cells) × Cell) × ℚ =>
      offers x.1.1.1 x.1.1.2 x.1.2 x.2) (encPair hereCode encRat) encBool := by
  have p := fst hereCode encRat
  have a := (p.fst'.fst'.prod (snd hereCode encRat)).prod p.snd'
  have i := fst (encPair capCode nodeCode) nodeCode
  have v := snd (encPair capCode nodeCode) nodeCode
  have test := suitable_poly.comp (i.fst'.prod (i.snd'.prod v))
  have filt := filterWith test a p.fst'.snd'
  exact bool_not.comp ((listIsEmpty' nodeCode).comp filt)

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.primary_poly
#print axioms Reservations.Paper.Flex.Measure.offers_poly
