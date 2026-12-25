import JoinProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! # Bit complexity of the nonmetric parity solver -/

namespace Reservations.Join
open MetricTSP Turing Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] encUnary encNat encList encPair
private abbrev L := encPair encNat encNat
private abbrev K := encPair encUnary natEncoding

theorem width_poly : ComputableInPolyTime width encUnary encUnary :=
  unary_add' (unary_mul' (const 2) id') (const 1)

theorem dim_poly : ComputableInPolyTime dim encUnary encUnary :=
  unary_mul' id' width_poly

theorem range_poly : ComputableInPolyTime List.range encUnary natEncoding := by
  exact ((ComputableInPolyTime.map unary_to_binary).comp ComputableInPolyTime.range).of_enc_eq
    fun n => by simp only [Function.comp_apply,List.map_id']

theorem active_poly :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => active p.1.1 p.1.2 p.2)
      (encPair K encNat) encBool := by
  have hp := fst K encNat
  have hn := (fst encUnary natEncoding).comp hp
  have ho := (snd encUnary natEncoding).comp hp
  have hw := unary_to_binary.comp (width_poly.comp hn)
  have hi := snd K encNat
  have hl := binary_lt' (binary_mod' hi hw) (unary_to_binary.comp (unary_mul' (const 2) hn))
  exact bool_or' hl (contains ho (binary_div' hi hw))

theorem ports_poly :
    ComputableInPolyTime (fun p : ℕ × List ℕ => ports p.1 p.2) K natEncoding :=
  filterWithInput (list := fun p : ℕ × List ℕ => List.range (dim p.1))
    (test := fun p : ℕ × List ℕ => active p.1 p.2)
    (range_poly.comp (dim_poly.comp (fst encUnary natEncoding))) active_poly

theorem project_poly :
    ComputableInPolyTime (fun p : ℕ × Prim.Pair => project p.1 p.2)
      (encPair encUnary L) L := by
  have hw := unary_to_binary.comp (width_poly.comp (fst encUnary L))
  have he := snd encUnary L
  exact (binary_div' he.fst' hw).prod (binary_div' he.snd' hw)

theorem entry_poly :
    ComputableInPolyTime (fun p : List ℕ × Prim.Pair => entry p.1 p.2)
      (encPair natEncoding L) encNat := by
  have hp := fst natEncoding L
  have he := project_poly.comp ((Prim.cities_poly.comp hp).prod (snd natEncoding L))
  exact ite_decide (decide_eq' he.fst' he.snd') (const 0) (lookup_poly.comp (hp.prod he))

theorem expand_poly : ComputableInPolyTime expand natEncoding natEncoding := by
  have hk := dim_poly.comp Prim.cities_poly
  have hp := Prim.pairs_poly.comp hk
  have he := mapWithInput (f := entry) hp entry_poly
  exact (ComputableInPolyTime.cons encNat).comp ((unary_to_binary.comp hk).prod he)

theorem expandedMatch_poly :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => expandedMatch p.1 p.2)
      (encPair natEncoding natEncoding) edgesEncoding := by
  have hp := fst natEncoding natEncoding
  have hs := ports_poly.comp ((Prim.cities_poly.comp hp).prod (snd natEncoding natEncoding))
  exact minMatching_polyTime.comp ((expand_poly.comp hp).prod hs)

private abbrev C := encPair encUnary edgesEncoding
private abbrev D := ℕ × Edges

theorem same_poly :
    ComputableInPolyTime (fun p : (D × Prim.Pair) × Prim.Pair => same p.1.1.1 p.1.2 p.2)
      (encPair (encPair C L) L) encBool := by
  have hp := fst (encPair C L) L
  have he := (snd C L).comp hp
  have hn := (fst encUnary edgesEncoding).comp ((fst C L).comp hp)
  have hb := project_poly.comp (hn.prod (snd (encPair C L) L))
  exact bool_or' (bool_and' (hb.fst'.beq he.fst') (hb.snd'.beq he.snd'))
    (bool_and' (hb.fst'.beq he.snd') (hb.snd'.beq he.fst'))

theorem keep_poly :
    ComputableInPolyTime (fun p : D × Prim.Pair => keep p.1.1 p.1.2 p.2)
      (encPair C L) encBool := by
  have he := (snd encUnary edgesEncoding).comp (fst C L)
  have hf := filterWithInput (list := fun p : D × Prim.Pair => p.1.2)
    (test := fun p : D × Prim.Pair => same p.1.1 p.2) he same_poly
  exact (unary_mod' ((length_list L).comp hf) (const 2)).beq (const 1)

private theorem raw_labels_poly : ComputableInPolyTime edgePairs encUnary
    (encList (encPair encUnary encUnary)) := by
  unfold edgePairs
  fun_prop

theorem labels_poly : ComputableInPolyTime edgePairs encUnary edgesEncoding := by
  have h : ComputableInPolyTime (fun p : Prim.Pair => p) (encPair encUnary encUnary) L :=
    (unary_to_binary.comp (fst encUnary encUnary)).prod (unary_to_binary.comp (snd encUnary encUnary))
  exact ((ComputableInPolyTime.map h).comp raw_labels_poly).of_enc_eq fun n => by
    simp only [Function.comp_apply, List.map_id']

theorem compress_poly : ComputableInPolyTime (fun p : D => compress p.1 p.2) C edgesEncoding :=
  filterWithInput (list := fun p : D => edgePairs p.1) (test := fun p : D => keep p.1 p.2)
    (labels_poly.comp (fst encUnary edgesEncoding)) keep_poly

attribute [local irreducible] compress expandedMatch

theorem solve_poly :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => solve p.1 p.2)
      (encPair natEncoding natEncoding) edgesEncoding :=
  (compress_poly.comp
    ((Prim.cities_poly.comp (fst natEncoding natEncoding)).prod expandedMatch_poly)).of_enc_eq
      (fun p => by simp only [Function.comp_apply, solve])

attribute [local irreducible] solve

theorem rational_poly : ComputableInPolyTime rational
    (encPair matrixEncoding natEncoding) edgesEncoding :=
  (solve_poly.comp ((normalize_poly.comp (fst matrixEncoding natEncoding)).prod
    (snd matrixEncoding natEncoding))).of_enc_eq
      (fun p => by simp only [Function.comp_apply,rational])

end Reservations.Join
