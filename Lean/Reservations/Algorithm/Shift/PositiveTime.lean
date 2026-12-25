import Shift.Positive

/-! # Polynomial cost of the exact positive-part test -/
namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair Column.u Column.ds
  cheapest value values rate

abbrev scoreArgs := encPair encRat (encPair encRat encRat)
abbrev basisEnc := encPair suppliedEncoding layoutEnc

theorem unitMarkup_poly :
    ComputableInPolyTime (fun p : ℚ × ℚ => unitMarkup p.1 p.2) (encPair encRat encRat)
      encRat := by
  have ht := fst encRat encRat
  have hq := snd encRat encRat
  have he := rat_sub' (rat_sub' (rat_div' hq ht) (const 1)) (const Column.u)
  have hp := ite_decide (rat_le' (const 0) he) he (const 0)
  exact (rat_div' hp (const (1+Column.u))).of_enc_eq fun p => by
    simp only [unitMarkup,max_def]

theorem unitScore_poly :
    ComputableInPolyTime (fun p : ℚ × ℚ × ℚ => unitScore p.1 p.2.1 p.2.2) scoreArgs encRat := by
  have hz := fst encRat (encPair encRat encRat)
  have hp := snd encRat (encPair encRat encRat)
  have ha := rat_mul' (const (1+Column.u)) hz
  have hb := rat_mul' (const Column.ds) (rat_add' (const 1) (rat_mul' (const 2) hz))
  have hc := rat_div' (rat_mul' (const Column.ds) hp.fst') (const 2)
  have hd := rat_mul' ha (rat_sub' (const (Column.ds/(1+Column.u))) hp.snd')
  exact rat_add' (rat_sub' (rat_sub' ha hb) hc) hd

theorem pairMinimum_poly :
    ComputableInPolyTime (fun p : MatrixInput × Event => pairMinimum p.1 p.2)
      (encPair matrixEncoding eventEnc) encRat := by
  have hm := fst matrixEncoding eventEnc
  have he := (snd matrixEncoding eventEnc).snd'.snd'.fst'
  have hl := Prim.pairs_poly.comp (Prim.cities_poly.comp (normalize_poly.comp hm))
  exact value_poly.comp (hm.prod (cheapest_poly.comp (hm.prod (hl.prod he))))

attribute [local irreducible] unitScore unitMarkup pairMinimum

theorem siteGain_poly :
    ComputableInPolyTime (fun p : Raw × Event => siteGain p.1 p.2)
      (encPair suppliedEncoding eventEnc) encRat := by
  have hp := fst suppliedEncoding eventEnc
  have ha := snd suppliedEncoding eventEnc
  have hw := values_poly.comp (hp.prod ha.snd'.snd')
  have hm := pairMinimum_poly.comp (hp.fst'.prod ha)
  have he := rat_add' hw.snd'.snd'.fst' hw.snd'.snd'.snd'
  have ht := unitMarkup_poly.comp (ha.fst'.prod hm)
  have hu := unitScore_poly.comp ((rate_poly.comp hw).prod (he.prod ht))
  exact rat_mul' ha.fst' hu

theorem positiveRows_poly :
    ComputableInPolyTime (fun p : Raw × Layout => positiveRows p.1 p.2)
      basisEnc eventListEnc :=
  filterWith (rat_le' (const 0) siteGain_poly) (fst suppliedEncoding layoutEnc)
    (historyRows_poly.comp (snd suppliedEncoding layoutEnc))

end Reservations.ShiftMachine
