import CloudCoverPrice
import CloudSideTimePrice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPower

/-! Compilation costs are polynomial in the sparse description, unary
dimension and rational price list. Ternary powers are binary integers. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

abbrev addrEnc := encList encNat
abbrev sparseEnc := encPair addrEnc (encPair addrEnc encIntBin)
abbrev solverEnc := encPair (encPair encUnary rowsEnc) integerListEnc
abbrev descriptionEnc := encPair encUnary (encPair (encList sparseEnc) ratListEnc)
abbrev Description := ℕ × List Sparse × List ℚ

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList

theorem marks_poly {α : Type} {e : α ↪ List Bool} {L : α → List ℕ} {k : α → ℕ}
    (hL : ComputableInPolyTime L e addrEnc) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun p => marks (L p) (k p)) e encIntBin := by
  have hp := beq (snd encNat encNat) (fst encNat encNat)
  have terms := filterWith hp (unary_to_binary.comp hk) hL
  exact intBin_natCast.comp (unary_to_binary.comp ((length_list encNat).comp terms))

theorem row_poly :
    ComputableInPolyTime (fun p : ℕ × Sparse => row p.1 p.2)
      (encPair encUnary sparseEnc) recordEnc := by
  have hp := fst sparseEnc encUnary
  have hk := snd sparseEnc encUnary
  have hf := intBin_sub' (marks_poly hp.fst' hk) (marks_poly hp.snd'.fst' hk)
  have hr := snd encUnary sparseEnc
  exact (mapWith hf hr (range.comp (fst encUnary sparseEnc))).prod hr.snd'.snd'

theorem power_poly {α : Type} {e : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun p => (↑((3:ℕ)^(k p)) : ℤ)) e encIntBin :=
  intBin_natCast.comp (binary_pow.comp ((const (3:ℕ)).prod hk))

theorem coefficient_poly :
    ComputableInPolyTime (fun p : List ℚ × ℕ => coefficient p.1 p.2)
      (encPair ratListEnc encUnary) encIntBin := by
  have hx := fst ratListEnc encUnary
  have hk := snd ratListEnc encUnary
  have hn := (length_list encRat).comp hx
  have hi := listGetDWithInput (integerize_poly.comp hx) hk 0
  exact ite_decide (unary_lt' hk hn)
    (intBin_add' (intBin_mul' (power_poly hn) hi) (power_poly hk)) (const 0)

theorem task_poly :
    ComputableInPolyTime (fun p : Description => task p.1 p.2.1 p.2.2)
      descriptionEnc solverEnc := by
  have hn := fst encUnary (encPair (encList sparseEnc) ratListEnc)
  have hl := snd encUnary (encPair (encList sparseEnc) ratListEnc)
  have rows := mapWith row_poly hn hl.fst'
  have cost := mapWith coefficient_poly hl.snd' (range.comp hn)
  exact (hn.prod rows).prod cost

theorem answer_poly {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (fun p : Description => answer solve p.1 p.2.1 p.2.2)
      descriptionEnc ratListEnc := h.comp task_poly

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.answer_poly
