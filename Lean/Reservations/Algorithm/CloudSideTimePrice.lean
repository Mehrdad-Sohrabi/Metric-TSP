import CloudSideCosts
import CloudSideTimeSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup

/-!
# Polynomial-time construction of the integer cut prices

Use unary indexing only for city coordinates and list positions. A product
of rational denominators need not have polynomial *value*. It and every
division by a denominator are computed in binary.
-/
namespace Reservations.Paper.SmallCut
open Turing Turing.MultiTapeTM ComputableInPolyTime MetricTSP
set_option maxHeartbeats 1800000

abbrev wallEnc := encList encNat
abbrev ratListEnc := encList encRat
abbrev inputCostEnc := encPair encUnary (encPair wallEnc ratListEnc)

private def location {α : Type} [DecidableEq α] (L : List α) (p : α) := L.idxOf p

private theorem location_eq (L : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    location L p = L.idxOf p := by
  unfold location
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.idxOf_cons,beq_iff_eq,ih]

section
attribute [local irreducible] encUnary encNat encRat encIntBin encList encPair

theorem pairs_poly :
    ComputableInPolyTime edgePairs encUnary (encList (encPair encUnary encUnary)) := by
  have hn := fst encUnary encUnary
  have hi := snd encUnary encUnary
  have h := unary_lt' hn hi
  have hl := filterWith h hi (range.comp hn)
  have hid : ComputableInPolyTime (fun p : ℕ × ℕ => p)
      (encPair encUnary encUnary) (encPair encUnary encUnary) := id'
  exact flatMapWith (mapWith hid hi hl) id' range

theorem edge_poly {α : Type} {e : α ↪ List Bool} {n i j : α → ℕ} {xs : α → List ℚ}
    (hn : ComputableInPolyTime n e encUnary)
    (hxs : ComputableInPolyTime xs e ratListEnc)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun p => edgeEntry (n p) (xs p) (i p) (j p)) e encRat := by
  have hl := pairs_poly.comp hn
  have hp := (unary_min.comp (hi.prod hj)).prod (unary_max.comp (hi.prod hj))
  have hidx : ComputableInPolyTime
      (fun p => (edgePairs (n p)).idxOf (min (i p) (j p),max (i p) (j p))) e encUnary :=
    (idxOfWithInput hl hp).of_enc_eq fun p => congrArg encUnary (location_eq _ _).symm
  exact ite_decide (decide_eq' hi hj) (const 0) (listGetDWithInput hxs hidx 0)

theorem quantity_poly :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ × List ℚ) × ℕ => quantity p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair inputCostEnc encUnary) encRat := by
  have hp := fst inputCostEnc encUnary
  have hk := snd inputCostEnc encUnary
  have hn := hp.fst'
  have hD := hp.snd'.fst'
  have hsub := unary_sub' hk hn
  have hi := unary_div' hsub hn
  have hj := unary_mod' hsub hn
  have hwall := bool_or' (contains hD (unary_to_binary.comp hi)) (contains hD (unary_to_binary.comp hj))
  have h := edge_poly hn hp.snd'.snd' hi hj
  exact ite_decide (unary_lt' hk hn) (const 0) (ComputableInPolyTime.ite hwall (const 0) h)

theorem amounts_poly :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℚ => amounts p.1 p.2.1 p.2.2)
      inputCostEnc ratListEnc :=
  mapWith quantity_poly id' (range.comp (dim_poly.comp (fst encUnary (encPair wallEnc ratListEnc))))

theorem denominator_poly : ComputableInPolyTime denominator ratListEnc encNat :=
  binary_prod.comp (ComputableInPolyTime.map rat_den)

theorem clear_poly :
    ComputableInPolyTime (fun p : ℕ × ℚ => clear p.1 p.2)
      (encPair encNat encRat) encIntBin := by
  have hm := fst encNat encRat
  have hq := snd encNat encRat
  have hd := binary_div' hm (rat_den.comp hq)
  exact intBin_mul' (rat_num.comp hq) (intBin_natCast.comp hd)

theorem integerize_poly : ComputableInPolyTime integerize ratListEnc integerListEnc :=
  mapWith clear_poly denominator_poly id'

theorem coefficients_poly :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℚ => coefficients p.1 p.2.1 p.2.2)
      inputCostEnc integerListEnc :=
  integerize_poly.comp amounts_poly
end
end Reservations.Paper.SmallCut
#print axioms Reservations.Paper.SmallCut.coefficients_poly
