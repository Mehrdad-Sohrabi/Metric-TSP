import CloudWallPioneer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Rational comparisons and the first minimum in polynomial time. -/
namespace Reservations.Paper.Due
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1700000
set_option maxRecDepth 9800
abbrev crossingCode := encPair fullCode (encPair nodeCode nodeCode)
abbrev lowerCostCode := encPair (encPair fullCode indexCode) indexCode
abbrev unbeatenCode := encPair (encPair fullCode linksCode) indexCode
section
attribute [local irreducible] encList encPair encRat encNat encUnary encBool
attribute [local irreducible] Receipt.pairs Market.quoteAt

theorem points_poly : ComputableInPolyTime (fun p : ℕ × Cell => points p.1 p.2)
    (encPair encUnary nodeCode) nodeCode := by
  have i := contains (fst nodeCode encNat) (snd nodeCode encNat)
  exact filterWith i (snd encUnary nodeCode) (binary_range.comp (fst encUnary nodeCode))

theorem crossings_poly :
    ComputableInPolyTime (fun p : Vectors × Cell × Cell => crossings p.1 p.2.1 p.2.2)
      crossingCode linksCode := by
  have p := id' (encIn:=crossingCode)
  have n := p.fst'.fst'
  exact Receipt.pairs_poly.comp ((points_poly.comp (n.prod p.snd'.fst')).prod
    (points_poly.comp (n.prod p.snd'.snd')))

theorem priorIndex_poly :
    ComputableInPolyTime (fun p : Index × Index => priorIndex p.1 p.2)
      (encPair indexCode indexCode) encBool := by
  have a := fst indexCode indexCode
  have b := snd indexCode indexCode
  exact bool_or' (binary_lt' a.fst' b.fst') (bool_and' (decide_eq' a.fst' b.fst')
    (binary_lt' a.snd' b.snd'))

theorem ask_poly :
    ComputableInPolyTime (fun p : Vectors × Index => ask p.1 p.2)
      (encPair fullCode indexCode) encRat :=
  Receipt.price_poly.comp ((Receipt.tariff_poly.comp (fst fullCode indexCode)).prod
    (snd fullCode indexCode))

attribute [local irreducible] priorIndex ask

theorem lowerCost_poly : ComputableInPolyTime
    (fun p : (Vectors × Index) × Index => lowerCost p.1.1 p.1.2 p.2) lowerCostCode encBool := by
  have p := id' (encIn:=lowerCostCode)
  have a := ask_poly.comp (p.fst'.fst'.prod p.snd')
  have b := ask_poly.comp p.fst'
  exact bool_or' (rat_lt' a b) (bool_and' (decide_eq' a b)
    (priorIndex_poly.comp (p.snd'.prod p.fst'.snd')))

attribute [local irreducible] lowerCost

theorem unbeaten_poly : ComputableInPolyTime
    (fun p : (Vectors × Rows) × Index => unbeaten p.1.1 p.1.2 p.2) unbeatenCode encBool := by
  have p := id' (encIn:=unbeatenCode)
  exact (listIsEmpty' indexCode).comp (filterWith lowerCost_poly (p.fst'.fst'.prod p.snd') p.fst'.snd')

attribute [local irreducible] crossings unbeaten

theorem pioneer_poly :
    ComputableInPolyTime (fun p : Vectors × Cell × Cell => pioneer p.1 p.2.1 p.2.2)
      crossingCode indexCode := by
  have p := id' (encIn:=crossingCode)
  have es := filterWith unbeaten_poly (p.fst'.prod crossings_poly) crossings_poly
  exact listGetD_binary (encA:=indexCode) (0,0) es (const 0)
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.pioneer_poly
