import Shift.GraphTime
import Shift.Triples

/-! # Polynomial enumeration with one induced-component computation per triple -/

namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair link touch gather

abbrev proposalEnc := encPair pairEnc toursEncoding
abbrev proposalsEnc := encList proposalEnc

theorem remove_poly :
    ComputableInPolyTime (fun p : Node × Nodes => remove p.1 p.2)
      (encPair natEncoding toursEncoding) toursEncoding := by
  have hne := (snd natEncoding natEncoding).bne (fst natEncoding natEncoding)
  exact filterWith hne (fst natEncoding toursEncoding) (snd natEncoding toursEncoding)

theorem rest_poly :
    ComputableInPolyTime (fun p : Nodes × Node × Node => rest p.1 p.2)
      (encPair toursEncoding pairEnc) toursEncoding := by
  have hl := fst toursEncoding pairEnc
  have hp := snd toursEncoding pairEnc
  have hu := remove_poly.comp (hp.fst'.prod hl)
  exact remove_poly.comp (hp.snd'.prod hu)

theorem pairs_poly : ComputableInPolyTime pairs toursEncoding (encList pairEnc) := by
  have hl := fst toursEncoding natEncoding
  have hu := snd toursEncoding natEncoding
  have hpair : ComputableInPolyTime (fun p : Node × Node => p) pairEnc pairEnc := id'
  have hrow := mapWith hpair hu hl
  exact flatMapWith hrow id' id'

attribute [local irreducible] pairs rest

theorem triples_poly :
    ComputableInPolyTime (fun p : Cells.Query × Nodes => triples p.1 p.2)
      subgraphEnc proposalsEnc := by
  have hq := fst subgraphEnc pairEnc
  have hp := snd subgraphEnc pairEnc
  have hrest := rest_poly.comp (hq.snd'.prod hp)
  have hw := fst (encPair pairEnc subgraphEnc) natEncoding
  have ha := snd (encPair pairEnc subgraphEnc) natEncoding
  have hmk := hw.fst'.prod (gather_poly.comp (hw.snd'.prod ha))
  have hrow := mapWith hmk (hp.prod (hq.fst'.prod hrest)) hrest
  have hall := flatMapWith hrow id' (pairs_poly.comp (snd Cells.queryEnc toursEncoding))
  exact hall.of_enc_eq fun p => by
    simp only [Function.comp_apply,triples]
    rfl

theorem viable_poly :
    ComputableInPolyTime (fun p : Cells.Query × Proposal => viable p.1 p.2)
      (encPair Cells.queryEnc proposalEnc) encBool := by
  have hq := fst Cells.queryEnc proposalEnc
  have hp := snd Cells.queryEnc proposalEnc
  have hu := hq.prod hp.fst'.fst'
  have hv := hq.prod hp.fst'.snd'
  have ha := link_poly.comp (hu.prod hp.fst'.snd')
  exact bool_and' (bool_and' ha (touch_poly.comp (hu.prod hp.snd')))
    (touch_poly.comp (hv.prod hp.snd'))

theorem proposals_poly :
    ComputableInPolyTime (fun p : Cells.Query × Nodes => proposals p.1 p.2)
      subgraphEnc proposalsEnc :=
  filterWith viable_poly (fst Cells.queryEnc toursEncoding) triples_poly

end Reservations.ShiftMachine
