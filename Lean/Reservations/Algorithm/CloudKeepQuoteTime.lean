import CloudKeepQuote
import CloudFlexRiseTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial bit complexity of discounted label prices -/
namespace Reservations.Paper.Basis.ScanPrice
open Turing Turing.MultiTapeTM ComputableInPolyTime MetricTSP SmallCut Flex Flex.Measure
set_option maxHeartbeats 1600000
set_option maxRecDepth 8800

abbrev oneCode := encPair encRat nodesCode
abbrev ledgerCode := encList oneCode
abbrev lotCode := encPair arcCode (encPair ledgerCode encBool)
abbrev callCode := encPair arcCode positionCode
abbrev lotInput := encPair lotCode positionCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair edgeEntry edgePairs
attribute [local irreducible] Column.rho Column.B Column.mu Paths.Price.η cap

theorem sale_poly : ComputableInPolyTime sale arcCode (encList positionCode) :=
  filterWith acrossRow_poly ((const (0:ℚ)).prod (snd rateCode sidesCode))
    (SmallCut.pairs_poly.comp (fst rateCode sidesCode).fst'.fst')

attribute [local irreducible] sale

theorem winner_poly {α : Type} {enc : α ↪ List Bool} {v : α → Item}
    {f : α → Index → ℚ} (hv : ComputableInPolyTime v enc arcCode)
    (hf : ComputableInPolyTime (fun p : α × Index => f p.1 p.2) (encPair enc positionCode) encRat) :
    ComputableInPolyTime (fun p => winner (v p) (f p)) enc positionCode := by
  have p := fst (encPair enc positionCode) positionCode
  have e := snd (encPair enc positionCode) positionCode
  have cmp := rat_lt' (hf.comp (p.fst'.prod e)) (hf.comp p)
  have items := sale_poly.comp hv
  have win := (listIsEmpty' positionCode).comp (filterWith cmp id' (items.comp (fst enc positionCode)))
  exact listHeadDWithInput (filterWith win id' items) (const (0,0))

theorem first_poly :
    ComputableInPolyTime (fun p : Item × Index => first p.1 p.2) callCode encRat := by
  have v := (fst arcCode positionCode).fst'.fst'
  have e := snd arcCode positionCode
  exact SmallCut.edge_poly v.fst' v.snd'.fst' e.fst' e.snd'

attribute [local irreducible] first winner

theorem flat_poly :
    ComputableInPolyTime (fun p : Item × Index => flat p.1 p.2) callCode encRat :=
  minPoly (const Column.rho)
    (rat_sub' (rat_div' first_poly (fst arcCode positionCode).fst'.snd') (const 1))

attribute [local irreducible] flat

theorem unit_poly :
    ComputableInPolyTime (fun p : Item × Index => unit p.1 p.2) callCode encRat := by
  have v := (fst arcCode positionCode).fst'.fst'
  have e := snd arcCode positionCode
  exact rat_mul' (SmallCut.edge_poly v.fst' v.snd'.snd' e.fst' e.snd') flat_poly

theorem mean_poly : ComputableInPolyTime mean arcCode encRat :=
  rat_div' (rationalSum_poly.comp (mapWith unit_poly id' sale_poly))
    (pair_poly.comp ((fst rateCode sidesCode).fst'.prod (snd rateCode sidesCode)))

theorem lowerOne_poly :
    ComputableInPolyTime (fun p : (ℚ × Index) × Cell => lowerOne p.1.1 p.1.2 p.2)
      (encPair (encPair encRat positionCode) nodeCode) encRat := by
  have p := fst (encPair encRat positionCode) nodeCode
  have W := snd (encPair encRat positionCode) nodeCode
  have i := contains W (unary_to_binary.comp p.snd'.fst')
  have j := contains W (unary_to_binary.comp p.snd'.snd')
  exact ComputableInPolyTime.ite (bool_or' i j) p.fst' (const 0)

theorem lowerGroup_poly :
    ComputableInPolyTime (fun p : (Lot × Index) × (ℚ × Cells) =>
      lowerGroup p.1.1.1.1.2 p.1.2 p.2) (encPair lotInput oneCode) encRat := by
  have p := fst lotInput oneCode
  have w := snd lotInput oneCode
  have s := p.fst'.fst'.fst'.snd'
  have u := rationalSum_poly.comp (mapWith lowerOne_poly (w.fst'.prod p.snd') w.snd')
  exact ite_decide (rat_lt' w.fst' s) u (const 0)

theorem retained_poly :
    ComputableInPolyTime (fun p : Lot × Index => retained p.1.1.1.2 p.1.2.1 p.2)
      lotInput encRat := by
  have p := fst lotCode positionCode
  have s := p.fst'.fst'.snd'
  have u := rationalSum_poly.comp (mapWith lowerGroup_poly id' p.snd'.fst')
  exact rat_mul' (const Column.B) (rat_div' u s)

attribute [local irreducible] retained

theorem surcharge_poly :
    ComputableInPolyTime (fun p : Lot × Index => surcharge p.1 p.2) lotInput encRat := by
  have p := fst lotCode positionCode
  have c := first_poly.comp (p.fst'.prod (snd lotCode positionCode))
  have u := rat_sub' (rat_div' c p.fst'.fst'.snd') (const Column.mu)
  exact rat_add' (maxPoly (const 0) u) retained_poly

attribute [local irreducible] surcharge

theorem total_poly :
    ComputableInPolyTime (fun p : Lot × Index => total p.1 p.2) lotInput encRat :=
  rat_add' (flat_poly.comp ((fst lotCode positionCode).fst'.prod (snd lotCode positionCode)))
    surcharge_poly

theorem raw_poly :
    ComputableInPolyTime (fun p : Lot × Index => raw p.1 p.2) lotInput encRat := by
  have p := fst lotCode positionCode
  have a := flat_poly.comp (p.fst'.prod (snd lotCode positionCode))
  have b := rat_mul' (const (1-Paths.Price.η)) a
  exact ComputableInPolyTime.ite p.snd'.snd' (rat_add' b surcharge_poly) total_poly

attribute [local irreducible] raw total

theorem cheapest_poly :
    ComputableInPolyTime (fun w : Lot => winner w.1 (raw w)) lotCode positionCode :=
  winner_poly (f:=raw) (fst arcCode (encPair ledgerCode encBool)) raw_poly

theorem capped_poly : ComputableInPolyTime capped lotCode encRat :=
  minPoly (const cap) (raw_poly.comp (id'.prod cheapest_poly))

attribute [local irreducible] capped

theorem buy_poly :
    ComputableInPolyTime (fun p : Lot × Bool => buy p.1 p.2) (encPair lotCode encBool) positionCode := by
  have p := fst lotCode encBool
  have v := fst arcCode (encPair ledgerCode encBool)
  have main := winner_poly (f:=total) v total_poly
  have low := winner_poly (v:=id) (f:=first) id' first_poly
  have t := ite_decide (rat_lt' capped_poly (const cap)) cheapest_poly (low.comp v)
  exact ComputableInPolyTime.ite (snd lotCode encBool) (main.comp p) (t.comp p)

end
end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.buy_poly
