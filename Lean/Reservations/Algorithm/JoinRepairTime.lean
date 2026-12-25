import JoinRepairProgram
import MetricTSP.Algorithm.EulerPolyTime

/-! # Polynomial time for all operations after the tests have been chosen -/

namespace Reservations.Price
open MetricTSP Turing Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] encUnary encNat encList encPair

abbrev pairEnc := encPair encNat encNat
abbrev testEnc := encPair pairEnc edgesEncoding
abbrev testsEnc := encList testEnc
abbrev dataEnc := encPair edgesEncoding testsEnc
abbrev requestEnc := encPair natEncoding dataEnc
abbrev taskEnc := encPair matrixEncoding dataEnc

theorem touches_poly :
    ComputableInPolyTime (fun p : ℕ × Prim.Pair => touches p.1 p.2)
      (encPair encNat pairEnc) encBool := by
  have hv := fst encNat pairEnc
  have he := snd encNat pairEnc
  exact bool_or' (he.fst'.beq hv) (he.snd'.beq hv)

theorem oddAt_poly :
    ComputableInPolyTime (fun p : Edges × ℕ => oddAt p.1 p.2)
      (encPair edgesEncoding encNat) encBool := by
  have hf := filterWith touches_poly (snd edgesEncoding encNat) (fst edgesEncoding encNat)
  exact (unary_mod' ((length_list pairEnc).comp hf) (const 2)).beq (const 1)

theorem oddList_poly :
    ComputableInPolyTime (fun p : ℕ × Edges => oddList p.1 p.2)
      (encPair encUnary edgesEncoding) natEncoding :=
  filterWith oddAt_poly (snd encUnary edgesEncoding)
    (Join.range_poly.comp (fst encUnary edgesEncoding))

theorem uses_poly :
    ComputableInPolyTime (fun p : Edges × Prim.Pair => uses p.1 p.2)
      (encPair edgesEncoding pairEnc) encBool := by
  have hl := fst edgesEncoding pairEnc
  have he := snd edgesEncoding pairEnc
  exact bool_or' (contains hl he) (contains hl (he.snd'.prod he.fst'))

theorem charge_poly :
    ComputableInPolyTime (fun p : (List ℕ × Prim.Pair) × Test => charge p.1.1 p.1.2 p.2)
      (encPair (encPair natEncoding pairEnc) testEnc) encNat := by
  have hp := fst (encPair natEncoding pairEnc) testEnc
  have ht := snd (encPair natEncoding pairEnc) testEnc
  have hb := uses_poly.comp (ht.snd'.prod hp.snd')
  have hl := lookup_poly.comp (hp.fst'.prod ht.fst')
  exact ComputableInPolyTime.ite hb (binary_mul.comp ((const 2).prod hl)) (const 0)

theorem changed_poly :
    ComputableInPolyTime (fun p : (List ℕ × Tests) × Prim.Pair => changed p.1.1 p.1.2 p.2)
      (encPair (encPair natEncoding testsEnc) pairEnc) encNat := by
  have hp := fst (encPair natEncoding testsEnc) pairEnc
  have he := snd (encPair natEncoding testsEnc) pairEnc
  have hi := hp.fst'.prod he
  have hsum := binary_sum.comp (mapWith charge_poly hi hp.snd')
  exact binary_add' (lookup_poly.comp hi) hsum

theorem priced_poly :
    ComputableInPolyTime (fun p : List ℕ × Tests => priced p.1 p.2)
      (encPair natEncoding testsEnc) natEncoding := by
  have hn := Prim.cities_poly.comp (fst natEncoding testsEnc)
  have hm := mapWith changed_poly id' (Prim.pairs_poly.comp hn)
  exact (ComputableInPolyTime.cons encNat).comp ((unary_to_binary.comp hn).prod hm)

attribute [local irreducible] priced oddList

theorem chosen_poly : ComputableInPolyTime chosen requestEnc edgesEncoding := by
  have hp := fst natEncoding dataEnc
  have ht := snd natEncoding dataEnc
  have hb := priced_poly.comp (hp.prod ht.snd')
  have ho := oddList_poly.comp ((Prim.cities_poly.comp hp).prod ht.fst')
  exact (Join.solve_poly.comp (hb.prod ho)).of_enc_eq fun p => by
    simp only [Function.comp_apply, chosen]

theorem hit_poly :
    ComputableInPolyTime (fun p : Edges × Test => hit p.1 p.2)
      (encPair edgesEncoding testEnc) encBool := by
  have hf := filterWith uses_poly (snd edgesEncoding testEnc).snd' (fst edgesEncoding testEnc)
  exact bool_not.comp ((listIsEmpty' pairEnc).comp hf)

theorem restore_poly :
    ComputableInPolyTime (fun p : Edges × Tests => restore p.1 p.2)
      dataEnc edgesEncoding := by
  have hf := filterWith hit_poly (fst edgesEncoding testsEnc) (snd edgesEncoding testsEnc)
  exact (ComputableInPolyTime.map (fst pairEnc edgesEncoding)).comp hf

attribute [local irreducible] chosen restore

theorem plan_poly : ComputableInPolyTime plan requestEnc edgesEncoding := by
  have ht := snd natEncoding dataEnc
  have hr := restore_poly.comp (chosen_poly.prod ht.snd')
  have ha := listAppend pairEnc
  have hf := ha.comp (ht.fst'.prod chosen_poly)
  exact (ha.comp ((ha.comp (hf.prod hr)).prod hr)).of_enc_eq fun p => by
    simp only [Function.comp_apply, plan]

attribute [local irreducible] plan

theorem solve_poly : ComputableInPolyTime solve taskEnc natEncoding := by
  have hp := fst matrixEncoding dataEnc
  have hf := plan_poly.comp ((normalize_poly.comp hp).prod (snd matrixEncoding dataEnc))
  exact eulerShortcut_polyTime.comp (hp.fst'.prod hf)

end Reservations.Price
