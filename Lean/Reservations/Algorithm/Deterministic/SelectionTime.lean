module

public import Deterministic.NormalizeTime
public import Deterministic.Choice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup

/-! ## Runtime for evaluating and comparing completed tours -/

@[expose] public section

namespace Reservations
open MetricTSP Turing Turing.MultiTapeTM ComputableInPolyTime

abbrev toursEncoding := encList natEncoding
abbrev menuEncoding := encList edgesEncoding

theorem header_poly :
    ComputableInPolyTime (fun p : List ℕ => p.headD 0) natEncoding encNat :=
  ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0

theorem lookup_poly :
    ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => lookup p.1 p.2)
      (encPair natEncoding (encPair encNat encNat)) encNat := by
  have ht := fst natEncoding (encPair encNat encNat)
  have he := snd natEncoding (encPair encNat encNat)
  have hi := (fst encNat encNat).comp he
  have hj := (snd encNat encNat).comp he
  have hn := header_poly.comp ht
  have hidx := binary_add' (binary_add' (const 1) (binary_mul.comp (hi.prod hn))) hj
  exact listGetD_binary 0 ht hidx

theorem price_poly :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => price p.1 p.2)
      (encPair natEncoding natEncoding) encNat := by
  have hi := fst natEncoding natEncoding
  have ht := snd natEncoding natEncoding
  have hr := (listAppend encNat).comp
    ((listDropWithInput ht (const 1)).prod (listTakeWithInput ht (const 1)))
  have hz := (ComputableInPolyTime.zip encNat encNat).comp (ht.prod hr)
  exact binary_sum.comp (mapWith lookup_poly hi hz)

theorem choose_poly :
    ComputableInPolyTime (fun p : List ℕ × List (List ℕ) => choose p.1 p.2)
      (encPair natEncoding toursEncoding) natEncoding := by
  let E := encPair natEncoding toursEncoding
  let r := fun p : List ℕ × List (List ℕ) => fun a b => price p.1 a ≤ price p.1 b
  have hcmp : ComputableInPolyTime
      (fun p : ((List ℕ × List (List ℕ)) × List ℕ) × List ℕ => decide (r p.1.1 p.1.2 p.2))
      (encCapturedComparison E natEncoding) encBool := by
    have hfst := fst (encPair E natEncoding) natEncoding
    have hi := (fst natEncoding toursEncoding).comp ((fst E natEncoding).comp hfst)
    have ha := (snd E natEncoding).comp hfst
    have hb := snd (encPair E natEncoding) natEncoding
    exact binary_le' (price_poly.comp (hi.prod ha)) (price_poly.comp (hi.prod hb))
  have hs := insertionSortWithInput (r := r) (snd natEncoding toursEncoding) hcmp
  exact (ComputableInPolyTime.headD (encA := natEncoding) (encL := toursEncoding) []).comp hs

theorem baseline_poly : ComputableInPolyTime baseline natEncoding natEncoding := by
  have hlen := ComputableInPolyTime.length_list encNat
  have hn := binary_min_unary' hlen header_poly
  have h := (ComputableInPolyTime.map unary_to_binary).comp (ComputableInPolyTime.range.comp hn)
  unfold baseline natEncoding
  simpa only [Function.comp_def, List.map_id'] using h

end Reservations
