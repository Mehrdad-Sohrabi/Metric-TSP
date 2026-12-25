import CloudSideTimePrice

/-!
# Complexity of enumerating pins and rational thresholds

Only the dimension and indices into the LP solution are unary.
The output uses binary city labels as required by the split tests.
-/
namespace Reservations.Paper.SmallCut
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 240000

abbrev jobEnc := encPair (encPair encUnary rowsEnc) integerListEnc
abbrev resultEnc := encList wallEnc
abbrev sweepEnc := encPair inputCostEnc encUnary
abbrev searchEnc := encPair rootEnc (encPair wallEnc integerListEnc)
abbrev dataEnc := encPair rootEnc (encPair wallEnc ratListEnc)

section
attribute [local irreducible] encUnary encNat encRat encIntBin encList encPair

attribute [local irreducible] dim system coefficients

theorem triples_poly : ComputableInPolyTime triples encUnary (encList tagsEnc) := by
  let two := encPair encUnary encUnary
  let three := encPair two encUnary
  have ha := fst two encUnary
  have hb := snd two encUnary
  have hab := fst three encUnary
  have hc := snd three encUnary
  have htriple := hab.fst'.snd'.prod (hab.snd'.prod hc)
  have h := mapWith htriple (id' (encIn:=three)) (range.comp ha.fst')
  have h' := flatMapWith h (id' (encIn:=two)) (range.comp (fst encUnary encUnary))
  exact flatMapWith h' id' range

attribute [local irreducible] triples

theorem selectCities_poly :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ × List ℚ) × ℕ => selectCities p.1.1 p.1.2.1 p.1.2.2 p.2)
      sweepEnc wallEnc := by
  have hp := fst sweepEnc encUnary
  have hi := snd sweepEnc encUnary
  have hD := hp.fst'.snd'.fst'
  have hz := hp.fst'.snd'.snd'
  have havoid := bool_not.comp (contains hD (unary_to_binary.comp hi))
  have hCompare := rat_le' (listGetDWithInput hz hp.snd' 0) (listGetDWithInput hz hi 0)
  have hn := (fst inputCostEnc encUnary).fst'
  have h : ComputableInPolyTime
      (fun p : (ℕ × List ℕ × List ℚ) × ℕ => selectCities p.1.1 p.1.2.1 p.1.2.2 p.2)
      sweepEnc (encList encUnary) :=
    filterWith (bool_and' havoid hCompare) (id' (encIn:=sweepEnc)) (range.comp hn)
  exact ((ComputableInPolyTime.map unary_to_binary).comp h).of_enc_eq fun p => by
    simp only [Function.comp_apply,List.map_id']

attribute [local irreducible] selectCities

theorem sweepCities_poly :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℚ => sweepCities p.1 p.2.1 p.2.2)
      inputCostEnc resultEnc :=
  mapWith selectCities_poly id' (range.comp (fst encUnary (encPair wallEnc ratListEnc)))

theorem target_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ × List ℤ) × Tags =>
        target p.1.1.1 p.1.1.2 p.1.2.2 p.2) (encPair searchEnc tagsEnc) jobEnc := by
  have hp := fst searchEnc tagsEnc
  have ht := snd searchEnc tagsEnc
  have hsys := system_poly.comp (hp.fst'.prod ht)
  exact ((dim_poly.comp hp.fst'.fst').prod hsys).prod hp.snd'.snd'

attribute [local irreducible] sweepCities target

theorem search_poly {solver : Solver} (h : ComputableInPolyTime solver jobEnc ratListEnc) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ × List ℤ => search solver p.1.1 p.1.2 p.2.1 p.2.2)
      searchEnc resultEnc := by
  have hp := fst searchEnc tagsEnc
  have hz := h.comp target_poly
  have hs := sweepCities_poly.comp (hp.fst'.fst'.prod (hp.snd'.fst'.prod hz))
  have hn := (fst rootEnc (encPair wallEnc integerListEnc)).fst'
  exact flatMapWith hs id' (triples_poly.comp hn)

attribute [local irreducible] search

theorem candidates_poly {solver : Solver} (h : ComputableInPolyTime solver jobEnc ratListEnc) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ × List ℚ => candidates solver p.1.1 p.1.2 p.2.1 p.2.2)
      dataEnc resultEnc := by
  have hp := fst rootEnc (encPair wallEnc ratListEnc)
  have hv := snd rootEnc (encPair wallEnc ratListEnc)
  have hc := coefficients_poly.comp (hp.fst'.prod hv)
  exact (search_poly h).comp (hp.prod (hv.fst'.prod hc))
end

end Reservations.Paper.SmallCut
#print axioms Reservations.Paper.SmallCut.candidates_poly
