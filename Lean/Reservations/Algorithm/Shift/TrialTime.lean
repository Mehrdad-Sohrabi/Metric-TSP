import Shift.TripleTime
import Shift.Trials

/-! # Polynomial time for the exact priority test and maximum -/

namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair together border

abbrev envEnc := Cells.sampleEnc
abbrev ratedEnc := encPair proposalEnc rowEnc
abbrev poolEnc := encList ratedEnc

theorem values_poly :
    ComputableInPolyTime (fun p : Raw × Proposal => values p.1 p.2)
      (encPair suppliedEncoding proposalEnc) rowEnc := by
  have hp := fst suppliedEncoding proposalEnc
  have hr := snd suppliedEncoding proposalEnc
  have hx := together_poly.comp (hp.prod hr.fst')
  have ha := border_poly.comp (hp.prod hr.fst'.fst')
  have hb := border_poly.comp (hp.prod hr.fst'.snd')
  have hc := (ComputableInPolyTime.flatten encNat).comp hr.snd'
  have hz := together_poly.comp (hp.prod (hr.fst'.fst'.prod hc))
  have he := rat_sub' (rat_sub' ha hx) hz
  exact hx.prod (he.prod ((rat_sub' ha (const 2)).prod (rat_sub' hb (const 2))))

attribute [local irreducible] proposals values

theorem listing_poly : ComputableInPolyTime (fun p : Environment × Nodes => listing p.1 p.2)
    (encPair envEnc toursEncoding) poolEnc := by
  have hp := fst envEnc toursEncoding
  have hl := proposals_poly.comp (hp.fst'.prod (snd envEnc toursEncoding))
  have hf := (snd suppliedEncoding proposalEnc).prod values_poly
  exact mapWith hf (hp.fst'.fst'.prod hp.snd') hl

theorem rate_poly : ComputableInPolyTime rate rowEnc encRat := by
  have hx := fst encRat (encPair encRat (encPair encRat encRat))
  have hb := (snd encRat (encPair encRat (encPair encRat encRat))).fst'
  exact rat_sub' (rat_sub' (const 1) hx) hb

theorem excess_poly : ComputableInPolyTime excess rowEnc encRat := by
  have he := (snd encRat (encPair encRat (encPair encRat encRat))).snd'
  exact (ite_decide (rat_le' he.fst' he.snd') he.snd' he.fst').of_enc_eq fun x => by
    simp only [excess,max_def]

theorem cutoff_poly : ComputableInPolyTime cutoff encRat encRat :=
  ite_decide (rat_le' id' (const Column.aH)) (const Column.f)
    (ite_decide (rat_le' id' (const 1)) (const Column.k0) (const Column.fH))

attribute [local irreducible] rate excess cutoff

theorem eligible_poly : ComputableInPolyTime eligible ratedEnc encBool := by
  have hw := snd proposalEnc rowEnc
  have ha := rat_le' hw.snd'.snd'.fst' (const Column.y)
  have hb := rat_le' hw.snd'.snd'.snd' (const Column.y)
  have hc := rat_le' hw.snd'.fst' (const Column.theta)
  have hz := rat_le' (cutoff_poly.comp (excess_poly.comp hw)) (rate_poly.comp hw)
  exact bool_and' (bool_and' (bool_or' ha hb) hc) hz

theorem preferred_poly : ComputableInPolyTime preferred ratedEnc encBool := by
  have hw := snd proposalEnc rowEnc
  exact bool_and' (rat_le' (excess_poly.comp hw) (const Column.y))
    (rat_le' (const Column.k0) (rate_poly.comp hw))

theorem high_poly : ComputableInPolyTime high ratedEnc encBool :=
  rat_le' (const Column.fH) (rate_poly.comp (snd proposalEnc rowEnc))

attribute [local irreducible] eligible preferred high

theorem special_poly : ComputableInPolyTime special poolEnc encBool := by
  have ha := ComputableInPolyTime.filter eligible_poly
  have hn := bool_not.comp (listIsEmpty' ratedEnc)
  have hh := hn.comp ((ComputableInPolyTime.filter high_poly).comp ha)
  have hp := hn.comp ((ComputableInPolyTime.filter preferred_poly).comp ha)
  exact bool_and' hh hp

theorem restricted_poly : ComputableInPolyTime restricted poolEnc poolEnc := by
  have ha := ComputableInPolyTime.filter eligible_poly
  exact ComputableInPolyTime.ite special_poly ((ComputableInPolyTime.filter preferred_poly).comp ha) ha

attribute [local irreducible] restricted

theorem winners_poly : ComputableInPolyTime winners poolEnc poolEnc := by
  let r := fun _ : Pool => fun i j : Rated => rate j.2 ≤ rate i.2
  have hr : ComputableInPolyTime (fun p : (Pool × Rated) × Rated =>
      decide (r p.1.1 p.1.2 p.2)) (encCapturedComparison poolEnc ratedEnc) encBool := by
    have ha := (fst (encPair poolEnc ratedEnc) ratedEnc).snd'.snd'
    have hb := (snd (encPair poolEnc ratedEnc) ratedEnc).snd'
    exact rat_le' (rate_poly.comp hb) (rate_poly.comp ha)
  exact insertionSortWithInput (r := r) restricted_poly hr

end Reservations.ShiftMachine
