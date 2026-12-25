import CloudKeepMeasures
import CloudKeepPortionTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Bit complexity of the static edge sums -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime MetricTSP SmallCut
set_option maxHeartbeats 1450000
set_option maxRecDepth 7600

abbrev rateCode := encPair fullCode encRat
abbrev arcCode := encPair rateCode sidesCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair edgePairs edgeEntry equalCity Column.mu

theorem bill_poly {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {x : α → List ℚ} {g : α → Edge → Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hx : ComputableInPolyTime x enc ratListEnc)
    (hg : ComputableInPolyTime (fun p : α × Edge => g p.1 p.2) (encPair enc positionCode) encBool) :
    ComputableInPolyTime (fun a => bill (n a,x a) (g a)) enc encRat := by
  have p := fst enc positionCode
  have e := snd enc positionCode
  have w := SmallCut.edge_poly (hn.comp p) (hx.comp p) e.fst' e.snd'
  have u := ComputableInPolyTime.ite hg w (const 0)
  exact rationalSum_poly.comp (mapWith u id' (SmallCut.pairs_poly.comp hn))

theorem crosses_poly :
    ComputableInPolyTime (fun p : Cell × Edge => crosses p.1 p.2)
      (encPair nodeCode positionCode) encBool := by
  have c := fst nodeCode positionCode
  have i := contains c (unary_to_binary.comp (snd nodeCode positionCode).fst')
  have j := contains c (unary_to_binary.comp (snd nodeCode positionCode).snd')
  exact bool_or' (bool_and' i (bool_not.comp j)) (bool_and' j (bool_not.comp i))

theorem border_poly :
    ComputableInPolyTime (fun p : Vectors × Cell => border p.1 p.2)
      (encPair fullCode nodeCode) encRat := by
  have v := fst fullCode nodeCode
  have e := fst (encPair fullCode nodeCode) positionCode
  exact bill_poly (g:=fun (p : Vectors × Cell) => crosses p.2) v.fst' v.snd'.snd'
    (crosses_poly.comp (e.snd'.prod (snd (encPair fullCode nodeCode) positionCode)))

theorem pair_poly :
    ComputableInPolyTime (fun p : Vectors × Arc => pair p.1 p.2)
      (encPair fullCode sidesCode) encRat := by
  have v := fst fullCode sidesCode
  have e := fst (encPair fullCode sidesCode) positionCode
  exact bill_poly (g:=fun (p : Vectors × Arc) => acrossRow (0,p.2)) v.fst' v.snd'.snd'
    (acrossRow_poly.comp (((const (0:ℚ)).prod e.snd').prod (snd (encPair fullCode sidesCode) positionCode)))

theorem below_poly :
    ComputableInPolyTime (fun p : (Rate × Arc) × Edge => below p.1.1 p.1.2 p.2)
      (encPair arcCode positionCode) encBool := by
  have p := fst arcCode positionCode
  have e := snd arcCode positionCode
  have h := acrossRow_poly.comp (((const (0:ℚ)).prod p.snd').prod e)
  have c := SmallCut.edge_poly p.fst'.fst'.fst' p.fst'.fst'.snd'.fst' e.fst' e.snd'
  exact bool_and' h (rat_lt' c (rat_mul' (const Column.mu) p.fst'.snd'))

attribute [local irreducible] crosses below pair

theorem same_poly :
    ComputableInPolyTime (fun p : Rate × Arc => equalCity p.1.1.1 p.2.1 p.2.2) arcCode encBool := by
  have a := snd rateCode sidesCode
  exact equalCity_poly.comp ((((fst rateCode sidesCode).fst'.fst').prod a.fst').prod a.snd')

theorem adjacent_poly :
    ComputableInPolyTime (fun p : Rate × Arc => adjacent p.1 p.2) arcCode encBool := by
  have hits := filterWith below_poly id'
    (SmallCut.pairs_poly.comp (fst rateCode sidesCode).fst'.fst')
  exact bool_and' (bool_not.comp same_poly) (bool_not.comp ((listIsEmpty' positionCode).comp hits))

theorem link_poly :
    ComputableInPolyTime (fun p : Rate × Arc => link p.1 p.2) arcCode encRat := by
  have v := (fst rateCode sidesCode).fst'
  have u := bill_poly (g:=fun p => below p.1 p.2) v.fst' v.snd'.snd' below_poly
  exact ComputableInPolyTime.ite same_poly (const 0) u

theorem above_poly :
    ComputableInPolyTime (fun p : Rate × Arc => above p.1 p.2) arcCode encRat := by
  have h := pair_poly.comp ((fst rateCode sidesCode).fst'.prod (snd rateCode sidesCode))
  exact ComputableInPolyTime.ite same_poly (const 0) (rat_sub' h link_poly)

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.above_poly
