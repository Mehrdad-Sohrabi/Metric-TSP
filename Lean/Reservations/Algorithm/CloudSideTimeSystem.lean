import CloudSideLinear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Time certificate for the LP rows

The dimension is a unary loop bound, as are all three city indices from
the search. The supplied root index is kept in binary even for malformed
inputs. Constraint coefficients and bounds use signed-binary integers.
-/
namespace Reservations.Paper.SmallCut
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1400000

abbrev integerListEnc := encList encIntBin
abbrev recordEnc := encPair integerListEnc encIntBin
abbrev rowsEnc := encList recordEnc
abbrev tagsEnc := encPair encUnary (encPair encUnary encUnary)
abbrev rootEnc := encPair encUnary encNat

section
attribute [local irreducible] encUnary encNat encIntBin encList encPair

theorem dim_poly : ComputableInPolyTime dim encUnary encUnary :=
  unary_add' id' (unary_mul' id' id')

theorem slot_poly :
    ComputableInPolyTime (fun p : Tags => slot p.1 p.2.1 p.2.2) tagsEnc encUnary := by
  have hn := fst encUnary (encPair encUnary encUnary)
  have hp := snd encUnary (encPair encUnary encUnary)
  exact unary_add' hn (unary_add' hp.snd' (unary_mul' hn hp.fst'))

theorem point_poly {α : Type} {e : α ↪ List Bool} {i k : α → ℕ}
    (hi : ComputableInPolyTime i e encNat) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun p => oneAt (i p) (k p)) e encIntBin :=
  ComputableInPolyTime.ite (beq hi (unary_to_binary.comp hk)) (const 1) (const 0)

theorem unitRow_poly (a b : ℤ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => unitRow p.1 p.2 a b) rootEnc recordEnc := by
  have hn := fst encUnary encNat
  have hi := snd encUnary encNat
  have h := point_poly (fst encNat encUnary) (snd encNat encUnary)
  have hrow := mapWith (intBin_mul' (const a) h) hi (range.comp (dim_poly.comp hn))
  exact hrow.prod (const b)

theorem diagonal_poly (a b : ℤ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => unitRow p.1 p.2 a b)
      (encPair encUnary encUnary) recordEnc :=
  (unitRow_poly a b).comp
    ((fst encUnary encUnary).prod (unary_to_binary.comp (snd encUnary encUnary)))

theorem arcRow_poly :
    ComputableInPolyTime (fun p : Tags => arcRow p.1 p.2.1 p.2.2) tagsEnc recordEnc := by
  have hn := fst encUnary (encPair encUnary encUnary)
  have hp := fst tagsEnc encUnary
  have hk := snd tagsEnc encUnary
  have hi := point_poly (unary_to_binary.comp hp.snd'.fst') hk
  have hj := point_poly (unary_to_binary.comp hp.snd'.snd') hk
  have hs := point_poly (unary_to_binary.comp (slot_poly.comp hp)) hk
  have hrow := mapWith (intBin_sub' (intBin_sub' hi hj) hs)
    (id' (encIn := tagsEnc)) (range.comp (dim_poly.comp hn))
  exact hrow.prod (const 0)

theorem arcRows_poly :
    ComputableInPolyTime
      (fun n : ℕ => (List.range n).flatMap fun i => (List.range n).map (arcRow n i))
      encUnary rowsEnc := by
  let e := encPair encUnary encUnary
  have hp := fst e encUnary
  have hj := snd e encUnary
  have h := arcRow_poly.comp (hp.fst'.prod (hp.snd'.prod hj))
  have hrow := mapWith h id' (range.comp (fst encUnary encUnary))
  exact flatMapWith hrow id' range

theorem rows_cons {α : Type} {e : α ↪ List Bool} {r : α → Record} {L : α → List Record}
    (hr : ComputableInPolyTime r e recordEnc) (hL : ComputableInPolyTime L e rowsEnc) :
    ComputableInPolyTime (fun p => r p :: L p) e rowsEnc :=
  (cons recordEnc).comp (hr.prod hL)

theorem rows_append {α : Type} {e : α ↪ List Bool} {L M : α → List Record}
    (hL : ComputableInPolyTime L e rowsEnc) (hM : ComputableInPolyTime M e rowsEnc) :
    ComputableInPolyTime (fun p => L p ++ M p) e rowsEnc :=
  (listAppend recordEnc).comp (hL.prod hM)

theorem system_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Tags => system p.1.1 p.1.2 p.2)
      (encPair rootEnc tagsEnc) rowsEnc := by
  have hr := fst rootEnc tagsEnc
  have hn := hr.fst'
  have ht := snd rootEnc tagsEnc
  have hpos := mapWith (diagonal_poly (-1) 0) hn (range.comp (dim_poly.comp hn))
  have hbox := mapWith (diagonal_poly 1 1) hn (range.comp hn)
  have ha := (diagonal_poly (-1) (-1)).comp (hn.prod ht.fst')
  have hb := (diagonal_poly (-1) (-1)).comp (hn.prod ht.snd'.fst')
  have hc := (diagonal_poly 1 0).comp (hn.prod ht.snd'.snd')
  have hz := (unitRow_poly 1 0).comp hr
  have hpin := rows_cons ha (rows_cons hb (rows_cons hc (rows_cons hz (const []))))
  exact rows_append (rows_append (rows_append hpos hbox) hpin) (arcRows_poly.comp hn)

end
end Reservations.Paper.SmallCut
#print axioms Reservations.Paper.SmallCut.system_poly
