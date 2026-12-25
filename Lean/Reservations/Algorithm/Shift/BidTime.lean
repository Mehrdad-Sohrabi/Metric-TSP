import Shift.Bids

/-! # The three labelled attachments at every actual deletion -/
namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM

abbrev Three := Prim.Pair × Prim.Pair × Prim.Pair
abbrev LabelsRow := Event × Three
abbrev Table := List LabelsRow
abbrev bidEnc := encPair edgesEncoding pairEnc
abbrev threeEnc := encPair Price.pairEnc (encPair Price.pairEnc Price.pairEnc)
abbrev labelsRowEnc := encPair eventEnc threeEnc
abbrev tableEnc := encList labelsRowEnc

def attachments (m : MatrixInput) (es : Edges) (a : Event) : Three :=
  let U := a.2.2.1.1
  let V := a.2.2.1.2
  let C := a.2.2.2.flatten
  let all := Prim.pairs (Prim.cities (normalize m))
  (cheapest m (es,U,V),cheapest m (es,V,C),cheapest m (all,U,C))

def labelRows (m : MatrixInput) (es : Edges) (data : Layout) : Table :=
  (historyRows data).map fun a => (a,attachments m es a)

open ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair between value

theorem permits_poly :
    ComputableInPolyTime (fun p : Bid × Prim.Pair => permits p.1 p.2)
      (encPair bidEnc Price.pairEnc) encBool := by
  have hp := fst bidEnc Price.pairEnc
  have he := snd bidEnc Price.pairEnc
  exact bool_and' (Price.uses_poly.comp (hp.fst'.prod he)) (between_poly.comp (hp.snd'.prod he))

theorem bidders_poly :
    ComputableInPolyTime (fun p : MatrixInput × Bid => bidders p.1 p.2)
      (encPair matrixEncoding bidEnc) edgesEncoding := by
  have hn := Prim.cities_poly.comp (normalize_poly.comp (fst matrixEncoding bidEnc))
  exact filterWith permits_poly (snd matrixEncoding bidEnc) (Prim.pairs_poly.comp hn)

theorem cheapest_poly :
    ComputableInPolyTime (fun p : MatrixInput × Bid => cheapest p.1 p.2)
      (encPair matrixEncoding bidEnc) Price.pairEnc := by
  let r := fun p : MatrixInput × Bid => fun a b => value p.1 a ≤ value p.1 b
  let E := encPair matrixEncoding bidEnc
  let L := Price.pairEnc
  have hr : ComputableInPolyTime (fun p : ((MatrixInput × Bid) × Prim.Pair) × Prim.Pair =>
      decide (r p.1.1 p.1.2 p.2)) (encCapturedComparison E L) encBool := by
    have hp := fst (encPair E L) L
    have hm := hp.fst'.fst'
    have ha := value_poly.comp (hm.prod hp.snd')
    have hb := value_poly.comp (hm.prod (snd (encPair E L) L))
    exact rat_le' ha hb
  have hs := insertionSortWithInput (r := r) bidders_poly hr
  exact (ComputableInPolyTime.headD (encA := L) (encL := edgesEncoding) (0,0)).comp hs

attribute [local irreducible] cheapest Prim.pairs

theorem attachments_poly :
    ComputableInPolyTime (fun p : (MatrixInput × Edges) × Event =>
      attachments p.1.1 p.1.2 p.2) (encPair (encPair matrixEncoding edgesEncoding) eventEnc)
      threeEnc := by
  have hp := fst (encPair matrixEncoding edgesEncoding) eventEnc
  have he := (snd (encPair matrixEncoding edgesEncoding) eventEnc).snd'.snd'
  have hc := (ComputableInPolyTime.flatten encNat).comp he.snd'
  have ha := Prim.pairs_poly.comp (Prim.cities_poly.comp (normalize_poly.comp hp.fst'))
  have hm := cheapest_poly.comp (hp.fst'.prod (hp.snd'.prod he.fst'))
  have hs := cheapest_poly.comp (hp.fst'.prod (hp.snd'.prod (he.fst'.snd'.prod hc)))
  have hz := cheapest_poly.comp (hp.fst'.prod (ha.prod (he.fst'.fst'.prod hc)))
  exact hm.prod (hs.prod hz)

theorem labelRows_poly :
    ComputableInPolyTime (fun p : (MatrixInput × Edges) × Layout =>
      labelRows p.1.1 p.1.2 p.2) (encPair (encPair matrixEncoding edgesEncoding) layoutEnc)
      tableEnc := by
  let E := encPair matrixEncoding edgesEncoding
  have hh := historyRows_poly.comp (snd E layoutEnc)
  exact mapWith ((snd E eventEnc).prod attachments_poly) (fst E layoutEnc) hh

end Reservations.ShiftMachine
