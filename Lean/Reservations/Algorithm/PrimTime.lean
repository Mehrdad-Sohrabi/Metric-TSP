import PrimCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial time for Prim's algorithm on binary matrices

A step only prepends a pair of vertex labels. Even a malformed matrix
can increase the encoded state by at most a linear function of input length.
-/

namespace Reservations.Prim
open Turing Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] encUnary encNat encList encPair
private abbrev K := List ℕ × Edges
private abbrev E := encPair natEncoding edgesEncoding
private abbrev L := encPair encNat encNat

theorem cities_poly : ComputableInPolyTime cities natEncoding encUnary :=
  binary_min_unary' (length_list encNat) header_poly

private theorem raw_pairs_poly : ComputableInPolyTime pairs encUnary
    (encList (encPair encUnary encUnary)) := by
  unfold pairs
  fun_prop

theorem pairs_poly : ComputableInPolyTime pairs encUnary edgesEncoding := by
  have hpair : ComputableInPolyTime (fun p : ℕ × ℕ => p)
      (encPair encUnary encUnary) L :=
    (unary_to_binary.comp (fst encUnary encUnary)).prod (unary_to_binary.comp (snd encUnary encUnary))
  exact ((ComputableInPolyTime.map hpair).comp raw_pairs_poly).of_enc_eq fun n => by
    simp only [Function.comp_apply, List.map_id']

theorem visited_poly : ComputableInPolyTime visited edgesEncoding natEncoding :=
  (ComputableInPolyTime.cons encNat).comp
    ((const 0).prod (ComputableInPolyTime.map (snd encNat encNat)))

private theorem crosses_poly :
    ComputableInPolyTime (fun p : K × Pair => crosses p.1.2 p.2)
      (encPair E L) encBool := by
  have hlist := visited_poly.comp ((snd natEncoding edgesEncoding).comp (fst E L))
  have hfst := (fst encNat encNat).comp (snd E L)
  have hsnd := (snd encNat encNat).comp (snd E L)
  exact bool_and' (contains hlist hfst) (bool_not.comp (contains hlist hsnd))

theorem candidates_poly :
    ComputableInPolyTime (fun p : K => candidates p.1 p.2) E edgesEncoding :=
  filterWithInput (list := fun p : K => pairs (cities p.1))
    (test := fun p : K => crosses p.2)
    (pairs_poly.comp (cities_poly.comp (fst natEncoding edgesEncoding))) crosses_poly

theorem pick_poly :
    ComputableInPolyTime (fun p : K => pick p.1 p.2) E L := by
  let r := fun p : K => fun a b => lookup p.1 a ≤ lookup p.1 b
  have hcmp : ComputableInPolyTime
      (fun p : (K × Pair) × Pair => decide (r p.1.1 p.1.2 p.2))
      (encCapturedComparison E L) encBool := by
    have hfst := fst (encPair E L) L
    have hi := (fst natEncoding edgesEncoding).comp ((fst E L).comp hfst)
    have ha := (snd E L).comp hfst
    have hb := snd (encPair E L) L
    exact binary_le' (lookup_poly.comp (hi.prod ha)) (lookup_poly.comp (hi.prod hb))
  have hs := insertionSortWithInput (r := r) candidates_poly hcmp
  exact (ComputableInPolyTime.headD (encA := L) (encL := edgesEncoding) (0,0)).comp hs

theorem advance_poly :
    ComputableInPolyTime (fun p : K => advance p.1 p.2) E edgesEncoding :=
  (ComputableInPolyTime.cons L).comp (pick_poly.prod (snd natEncoding edgesEncoding))

lemma growth (p : List ℕ) (es : Edges) :
    (edgesEncoding (advance p es)).length ≤ (edgesEncoding es).length + (6 * cities p + 10) := by
  have h₁ := length_encNat_le_log2 (pick_bound p es).1
  have h₂ := length_encNat_le_log2 (pick_bound p es).2
  have h₃ := Nat.log2_le_self (cities p)
  simp only [advance, edgesEncoding, encList_cons, List.length_append,
    length_frame, length_encPair]
  omega

theorem tree_poly : ComputableInPolyTime tree natEncoding edgesEncoding := by
  have hk : PolyBounded (fun p => (natEncoding p).length) cities := by
    simpa only [encUnary_apply, List.length_replicate] using cities_poly.polyBounded_length
  exact iterateWithInput_of_bounded_growth (step := advance)
    (unary_sub' cities_poly (const 1)) (const []) advance_poly
    (growth := fun p => 6 * cities p + 10)
    ⟨((PolyBounded.const 6).mul hk).add (.const 10), growth⟩

end Reservations.Prim
