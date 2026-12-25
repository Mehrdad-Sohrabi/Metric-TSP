import Shift.Components

/-! # Certificates for interval links and induced components -/

namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair Cells.edge

abbrev pairEnc := encPair natEncoding natEncoding
abbrev linkEnc := encPair Cells.queryEnc natEncoding
abbrev joinEnc := encPair linkEnc natEncoding
abbrev subgraphEnc := encPair Cells.queryEnc toursEncoding
abbrev subgraphStart := encPair subgraphEnc natEncoding

theorem hit_poly {α β γ : Type} {e : α ↪ List Bool} {k : β ↪ List Bool} {g : γ ↪ List Bool}
    {f : β × γ → Bool} {p : α → β} {l : α → List γ}
    (hf : ComputableInPolyTime f (encPair k g) encBool)
    (hp : ComputableInPolyTime p e k) (hl : ComputableInPolyTime l e (encList g)) :
    ComputableInPolyTime (fun x => existsHit (l x) (fun y => f (p x,y))) e encBool :=
  bool_not.comp ((listIsEmpty' g).comp (filterWith hf hp hl))

theorem between_poly :
    ComputableInPolyTime (fun p : (Node × Node) × Prim.Pair => between p.1.1 p.1.2 p.2)
      (encPair pairEnc Price.pairEnc) encBool := by
  have hn := fst pairEnc Price.pairEnc
  have he := snd pairEnc Price.pairEnc
  exact bool_or' (bool_and' (contains hn.fst' he.fst') (contains hn.snd' he.snd'))
    (bool_and' (contains hn.fst' he.snd') (contains hn.snd' he.fst'))

theorem joins_poly :
    ComputableInPolyTime
      (fun p : ((Cells.Query × Node) × Node) × Prim.Pair => joins p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair joinEnc Price.pairEnc) encBool := by
  have hn := fst joinEnc Price.pairEnc
  have he := snd joinEnc Price.pairEnc
  have hb := between_poly.comp ((hn.fst'.snd'.prod hn.snd').prod he)
  have hc := Cells.edge_poly.comp ((hn.fst'.fst'.prod he.fst').prod he.snd')
  exact bool_and' hb hc

theorem link_poly :
    ComputableInPolyTime (fun p : (Cells.Query × Node) × Node => link p.1.1 p.1.2 p.2)
      joinEnc encBool := by
  have hp := fst linkEnc natEncoding
  have he := Prim.pairs_poly.comp (Cells.count_poly.comp hp.fst')
  exact bool_and' (hp.snd'.bne (snd linkEnc natEncoding)) (hit_poly joins_poly id' he)

theorem together_poly :
    ComputableInPolyTime (fun p : Raw × Node × Node => together p.1 p.2.1 p.2.2)
      (encPair suppliedEncoding pairEnc) encRat := by
  have hp := fst suppliedEncoding pairEnc
  have hn := Prim.cities_poly.comp (normalize_poly.comp hp.fst')
  let E := encPair suppliedEncoding pairEnc
  have hpair := (fst E Price.pairEnc).snd'
  exact Cells.mass_poly (f := fun p : Raw × Node × Node => between p.2.1 p.2.2)
    hn hp.snd' (between_poly.comp (hpair.prod (snd E Price.pairEnc)))

theorem border_poly :
    ComputableInPolyTime (fun p : Raw × Node => border p.1 p.2)
      (encPair suppliedEncoding natEncoding) encRat := by
  have hp := fst suppliedEncoding natEncoding
  have hu := snd suppliedEncoding natEncoding
  exact Cells.measure_poly.comp (hp.prod ((const (0,0)).prod (hu.prod (const []))))

attribute [local irreducible] link

theorem touch_poly :
    ComputableInPolyTime (fun p : (Cells.Query × Node) × Nodes => touch p.1.1 p.1.2 p.2)
      (encPair linkEnc toursEncoding) encBool :=
  hit_poly link_poly (fst linkEnc toursEncoding) (snd linkEnc toursEncoding)

theorem visit_poly :
    ComputableInPolyTime (fun p : (Cells.Query × Nodes) × Node => visit p.1.1 p.1.2 p.2)
      subgraphStart encBool := by
  have hp := fst subgraphEnc natEncoding
  have hv := snd subgraphEnc natEncoding
  exact bool_or' (contains hp.snd' hv) (touch_poly.comp ((hp.fst'.prod hv).prod hp.snd'))

theorem extend_poly :
    ComputableInPolyTime (fun p : (Cells.Query × Nodes) × Nodes => extend p.1.1 p.1.2 p.2)
      (encPair subgraphEnc toursEncoding) toursEncoding := by
  have hp := fst subgraphEnc toursEncoding
  exact filterWith visit_poly (hp.fst'.prod (snd subgraphEnc toursEncoding)) hp.snd'

attribute [local irreducible] extend

theorem gather_poly :
    ComputableInPolyTime (fun p : (Cells.Query × Nodes) × Node => gather p.1.1 p.1.2 p.2)
      subgraphStart toursEncoding := by
  have hp := fst subgraphEnc natEncoding
  have hk := (length_list natEncoding).comp hp.snd'
  have hi := (ComputableInPolyTime.cons natEncoding).comp ((snd subgraphEnc natEncoding).prod (const []))
  have hs := extend_poly.comp ((fst subgraphStart toursEncoding).fst'.prod (snd subgraphStart toursEncoding))
  refine iterateWithInput_of_bounded_growth
    (step := fun p : (Cells.Query × Nodes) × Node => extend p.1.1 p.1.2)
    hk hi hs (growth := fun p => (toursEncoding p.1.2).length)
    ⟨hp.snd'.polyBounded_length,fun p s => ?_⟩
  unfold extend
  exact (length_encList_sublist natEncoding List.filter_sublist).trans (Nat.le_add_left _ _)

end Reservations.ShiftMachine
