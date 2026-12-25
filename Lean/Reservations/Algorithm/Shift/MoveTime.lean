import Shift.Move
import Shift.RefreshTime

/-! # Time certificates for replaying an arbitrary retained subset -/
namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair listing rate Column.mu
  ends expanded survives

abbrev replayEnc := encPair suppliedEncoding eventListEnc
abbrev refitEnc := encPair (encPair envEnc toursEncoding) pairEnc
abbrev stageRowEnc := encPair blockEnc stateEnc

theorem sameEnds_poly : ComputableInPolyTime
    (fun p : (Node × Node) × (Node × Node) => sameEnds p.1 p.2) (encPair pairEnc pairEnc)
    encBool := by
  have hu := fst pairEnc pairEnc
  have hv := snd pairEnc pairEnc
  exact bool_or' (hu.beq hv) ((hu.snd'.prod hu.fst').beq hv)

theorem contenders_poly :
    ComputableInPolyTime (fun p : Pool × (Node × Node) => contenders p.1 p.2)
      (encPair poolEnc pairEnc) poolEnc := by
  have hf := fst pairEnc ratedEnc
  have hs := (snd pairEnc ratedEnc).fst'.fst'
  exact filterWith (sameEnds_poly.comp (hf.prod hs))
    (snd poolEnc pairEnc) (fst poolEnc pairEnc)

theorem lead_poly : ComputableInPolyTime lead poolEnc ratedEnc := by
  let r := fun _ : Pool => fun i j : Rated => rate j.2 ≤ rate i.2
  have hr : ComputableInPolyTime (fun p : (Pool × Rated) × Rated =>
      decide (r p.1.1 p.1.2 p.2)) (encCapturedComparison poolEnc ratedEnc) encBool := by
    have ha := (fst (encPair poolEnc ratedEnc) ratedEnc).snd'.snd'
    have hb := (snd (encPair poolEnc ratedEnc) ratedEnc).snd'
    exact rat_le' (rate_poly.comp hb) (rate_poly.comp ha)
  have hs := insertionSortWithInput (r := r) id' hr
  exact (ComputableInPolyTime.headD (encA := ratedEnc) (encL := poolEnc) default).comp hs

theorem refit_poly : ComputableInPolyTime
    (fun p : (Environment × Nodes) × (Node × Node) => refit p.1.1 p.1.2 p.2)
    refitEnc proposalEnc := by
  have hl := listing_poly.comp (fst (encPair envEnc toursEncoding) pairEnc)
  have hp := snd (encPair envEnc toursEncoding) pairEnc
  exact (lead_poly.comp (contenders_poly.comp (hl.prod hp))).fst'

attribute [local irreducible] refit

theorem reapply_poly :
    ComputableInPolyTime (fun p : (Raw × List Event) × Event => reapply p.1.1 p.1.2 p.2)
      (encPair replayEnc eventEnc) recordEnc := by
  have hp := fst replayEnc eventEnc
  have ha := snd replayEnc eventEnc
  have hm := hp.fst'.fst'
  have hl := expanded_poly.comp ((hm.prod hp.snd').prod ha)
  have hq := (hm.prod (rat_mul' (const Column.mu) ha.fst')).prod hp.fst'.snd'
  have hn := Prim.cities_poly.comp (normalize_poly.comp hm)
  have he := ends_poly.comp (hn.prod ha)
  exact hl.prod (refit_poly.comp ((hq.prod hl).prod he))

attribute [local irreducible] reapply

theorem replayRow_poly :
    ComputableInPolyTime (fun p : (Raw × List Event) × (Block × State) =>
      replayRow p.1.1 p.1.2 p.2) (encPair replayEnc stageRowEnc) stageRowEnc := by
  have hp := fst replayEnc stageRowEnc
  have hr := snd replayEnc stageRowEnc
  have ht := hr.fst'.fst'
  have hn := Prim.cities_poly.comp (normalize_poly.comp hp.fst'.fst')
  have harg := (hn.prod (ht.prod (const (encOut := encNat) 0))).prod hp.snd'
  have hl := filterWith survives_poly harg hr.fst'.snd'.snd'
  have hf := fst (encPair eventListEnc encRat) recordEnc
  have hh := snd (encPair eventListEnc encRat) recordEnc
  have htest := contains hf.fst' (hf.snd'.prod hh)
  have hs := filterWith htest (hp.snd'.prod ht) hr.snd'.snd'
  have hw := fst (encPair replayEnc encRat) recordEnc
  have hrec := snd (encPair replayEnc encRat) recordEnc
  have hfn := reapply_poly.comp (hw.fst'.prod (hw.snd'.prod hrec))
  exact hr.fst'.prod (hl.prod (mapWith hfn (hp.prod ht) hs))

theorem replayLayout_poly :
    ComputableInPolyTime (fun p : (Raw × List Event) × Layout =>
      replayLayout p.1.1 p.2 p.1.2) (encPair replayEnc layoutEnc) layoutEnc :=
  mapWith replayRow_poly (fst replayEnc layoutEnc) (snd replayEnc layoutEnc)

end Reservations.ShiftMachine
