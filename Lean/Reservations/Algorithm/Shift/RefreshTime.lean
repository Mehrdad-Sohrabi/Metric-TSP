import Shift.Refresh
import Shift.MarkTime

/-! # Bit complexity of recomputing the live groups -/
namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair Column.mu Cells.search
  Cells.partition liveSize

abbrev contextEnc := encPair matrixEncoding eventEnc
abbrev cutoffEnc := encPair encUnary (encPair encRat encNat)
abbrev candidateEnc := encPair cutoffEnc natEncoding
abbrev survivesEnc := encPair cutoffEnc eventListEnc
abbrev groupEnc := encPair (encPair matrixEncoding eventListEnc) eventEnc

theorem citySet_poly : ComputableInPolyTime (fun p : ℕ × Node => citySet p.1 p.2)
    (encPair encUnary natEncoding) natEncoding := by
  have hr := Join.range_poly.comp (fst encUnary natEncoding)
  have hc := contains (fst natEncoding encNat) (snd natEncoding encNat)
  exact filterWith hc (snd encUnary natEncoding) hr

theorem ends_poly : ComputableInPolyTime (fun p : ℕ × Event => ends p.1 p.2)
    (encPair encUnary eventEnc) pairEnc := by
  have hn := fst encUnary eventEnc
  have hp := (snd encUnary eventEnc).snd'.snd'.fst'
  exact (citySet_poly.comp (hn.prod hp.fst')).prod (citySet_poly.comp (hn.prod hp.snd'))

attribute [local irreducible] ends

theorem origin_poly : ComputableInPolyTime (fun p : MatrixInput × Event => origin p.1 p.2)
    contextEnc natEncoding := by
  have hm := fst matrixEncoding eventEnc
  have ha := snd matrixEncoding eventEnc
  have hn := Prim.cities_poly.comp (normalize_poly.comp hm)
  have hl := (ends_poly.comp (hn.prod ha)).fst'
  have hh := (ComputableInPolyTime.headD (encA := encNat) (encL := natEncoding) 0).comp hl
  exact Cells.search_poly.comp ((hm.prod (rat_mul' (const Column.mu) ha.fst')).prod hh)

theorem group_poly : ComputableInPolyTime (fun p : MatrixInput × Event => group p.1 p.2)
    contextEnc toursEncoding := by
  have hq := (fst matrixEncoding eventEnc).prod (snd matrixEncoding eventEnc).fst'
  exact children_poly.comp ((Cells.partition_poly.comp hq).prod origin_poly)

theorem dropped_poly :
    ComputableInPolyTime (fun p : ((ℕ × ℚ × ℕ) × Node) × Event =>
      dropped p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) (encPair candidateEnc eventEnc)
      encBool := by
  have hp := fst candidateEnc eventEnc
  have ha := snd candidateEnc eventEnc
  have hu := hp.snd'
  have hi := hp.fst'.fst'.prod ha
  have hb := hp.fst'.snd'.fst'.beq ha.fst'
  have hc := binary_lt' hp.fst'.snd'.snd' (unary_to_binary.comp (liveSize_poly.comp hi))
  have he := ends_poly.comp hi
  exact bool_and' (bool_and' hb hc) (bool_or' (hu.beq he.fst') (hu.beq he.snd'))

attribute [local irreducible] dropped group

theorem survives_poly :
    ComputableInPolyTime (fun p : ((ℕ × ℚ × ℕ) × List Event) × Node =>
      survives p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair survivesEnc natEncoding) encBool := by
  have hp := fst survivesEnc natEncoding
  have hu := snd survivesEnc natEncoding
  exact bool_not.comp (hit_poly dropped_poly (hp.fst'.prod hu) hp.snd')

theorem expanded_poly :
    ComputableInPolyTime (fun p : (MatrixInput × List Event) × Event => expanded p.1.1 p.1.2 p.2)
      groupEnc toursEncoding := by
  have hp := fst (encPair matrixEncoding eventListEnc) eventEnc
  have ha := snd (encPair matrixEncoding eventListEnc) eventEnc
  have hn := Prim.cities_poly.comp (normalize_poly.comp hp.fst')
  have hk := unary_to_binary.comp (liveSize_poly.comp (hn.prod ha))
  have hc := hn.prod (ha.fst'.prod hk)
  exact filterWith survives_poly (hc.prod hp.snd') (group_poly.comp (hp.fst'.prod ha))

end Reservations.ShiftMachine
