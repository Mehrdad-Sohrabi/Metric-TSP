import CloudSupportRaw
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! # Binary polynomial-time certificates for the support transformation -/

namespace Reservations.Paper.Spread
open Turing Turing.MultiTapeTM ComputableInPolyTime Manuscript.FullSupport
set_option maxHeartbeats 1800000

abbrev qsEnc := encList encRat
abbrev pricesEnc := encPair encNat qsEnc
abbrev packedEnc := encPair pricesEnc qsEnc

section
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem common_poly : ComputableInPolyTime common encNat encRat :=
  rat_div' (const 2) (rat_sub' rat_natCast (const 1))

theorem flatArray_poly :
    ComputableInPolyTime (fun p : Packed => flatArray p.1.1 p.2) packedEnc qsEnc :=
  mapWith (fst encRat encRat)
    (common_poly.comp (fst pricesEnc qsEnc).fst') (snd pricesEnc qsEnc)

theorem shape_poly : ComputableInPolyTime shape packedEnc encBool := by
  have hm := fst pricesEnc qsEnc
  have hn := hm.fst'
  have hml := unary_to_binary.comp ((length_list encRat).comp hm.snd')
  have hal := unary_to_binary.comp ((length_list encRat).comp (snd pricesEnc qsEnc))
  have hsq := binary_mul.comp (hn.prod hn)
  have hprod := binary_mul.comp (hn.prod (binary_sub' hn (const 1)))
  have he := binary_div' hprod (const 2)
  exact bool_and' (bool_and' (binary_le' (const 3) hn) (decide_eq' hml hsq)) (decide_eq' hal he)

variable {score : Packed → ℚ} (hs : ComputableInPolyTime score packedEnc encRat)
include hs

theorem flatScore_poly : ComputableInPolyTime (flatScore score) packedEnc encRat :=
  hs.comp ((fst pricesEnc qsEnc).prod flatArray_poly)

theorem ready_poly : ComputableInPolyTime (ready score) packedEnc encBool :=
  bool_and' (bool_and' shape_poly (rat_lt' (const 0) hs))
    (rat_le' (const 0) (flatScore_poly hs))

theorem coefficient_poly : ComputableInPolyTime (coefficient score) packedEnc encRat :=
  rat_div' (rat_mul' (const radius) hs) (rat_add' hs (flatScore_poly hs))

theorem prepare_poly : ComputableInPolyTime (prepare score) packedEnc packedEnc := by
  have ht := coefficient_poly hs
  have hm := fst pricesEnc qsEnc
  have hleft := rat_sub' (const 1) ht
  have hright := rat_mul' ht (common_poly.comp hm.fst')
  have ha := fst (encPair encRat encRat) encRat
  have hv := snd (encPair encRat encRat) encRat
  have hu := rat_add' (rat_mul' ha.fst' hv) ha.snd'
  have hb := mapWith hu (hleft.prod hright) (snd pricesEnc qsEnc)
  exact ComputableInPolyTime.ite (ready_poly hs) (hm.prod hb) id'

theorem dispatch_poly {next : Packed → List ℕ} {fallback : (ℕ × List ℚ) → List ℕ}
    (ht : ComputableInPolyTime next packedEnc (encList encNat))
    (hf : ComputableInPolyTime fallback pricesEnc (encList encNat)) :
    ComputableInPolyTime (dispatch score next fallback) packedEnc (encList encNat) :=
  ComputableInPolyTime.ite (ready_poly hs) (ht.comp (prepare_poly hs))
    (hf.comp (fst pricesEnc qsEnc))

end
end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.prepare_poly
#print axioms Reservations.Paper.Spread.dispatch_poly
