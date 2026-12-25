import Shift.Shores

/-! # The complete deterministic time certificate for the final join and shortcut -/
namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair Price.uses
  forecast value between

theorem addSite_poly :
    ComputableInPolyTime (fun p : Table × LabelsRow => addSite p.1 p.2)
      (encPair tableEnc labelsRowEnc) tableEnc := by
  have hl := fst tableEnc labelsRowEnc
  have hr := snd tableEnc labelsRowEnc
  have hm := (ComputableInPolyTime.map (snd eventEnc threeEnc).fst').comp hl
  have hu := Price.uses_poly.comp (hm.prod hr.snd'.fst')
  exact ComputableInPolyTime.ite hu hl ((ComputableInPolyTime.cons labelsRowEnc).comp (hr.prod hl))

theorem indexed_poly : ComputableInPolyTime indexed tableEnc tableEnc := by
  have hp := (fst (encPair tableEnc tableEnc) labelsRowEnc).snd'
  have hq := snd (encPair tableEnc tableEnc) labelsRowEnc
  have hi : ComputableInPolyTime (fun x : Table => x) tableEnc tableEnc := id'
  refine foldlWith_of_bounded_growth (step := fun _ => addSite) hi hi (const [])
    (addSite_poly.comp (hp.prod hq)) hi.polyBounded_length ?_
  intro xs state r hr
  unfold addSite
  split
  · exact Nat.le_add_right _ _
  have hle := length_encList_sublist labelsRowEnc (List.singleton_sublist.mpr hr)
  simp only [tableEnc,encList_cons,List.length_append,length_frame,encList_nil,
    List.length_nil] at hle ⊢
  omega

theorem permittedEdges_poly :
    ComputableInPolyTime (fun p : ℕ × LabelsRow => permittedEdges p.1 p.2)
      (encPair encUnary labelsRowEnc) edgesEncoding := by
  have hn := fst encUnary labelsRowEnc
  have hp := (snd encUnary labelsRowEnc).fst'.snd'.snd'
  have hc := (ComputableInPolyTime.flatten encNat).comp hp.snd'
  exact filterWith between_poly (hp.fst'.fst'.prod hc) (Prim.pairs_poly.comp hn)

abbrev offerEnc := encPair (encPair matrixEncoding edgesEncoding) labelsRowEnc

theorem replacement_poly :
    ComputableInPolyTime (fun p : (MatrixInput × Edges) × LabelsRow =>
      replacement p.1.1 p.1.2 p.2) offerEnc Price.pairEnc := by
  have hp := fst (encPair matrixEncoding edgesEncoding) labelsRowEnc
  have hr := snd (encPair matrixEncoding edgesEncoding) labelsRowEnc
  have ho := forecast_poly.comp (hp.snd'.prod hr)
  have ha := hr.snd'.snd'.snd'
  have ht := rat_le' (value_poly.comp (hp.fst'.prod ho)) (value_poly.comp (hp.fst'.prod ha))
  exact ite_decide ht ho ha

attribute [local irreducible] indexed permittedEdges replacement

theorem source_poly :
    ComputableInPolyTime (fun p : (MatrixInput × Edges) × LabelsRow =>
      source p.1.1 p.1.2 p.2) offerEnc Price.sourceEnc := by
  have hm := (fst (encPair matrixEncoding edgesEncoding) labelsRowEnc).fst'
  have hr := snd (encPair matrixEncoding edgesEncoding) labelsRowEnc
  have hn := Prim.cities_poly.comp (normalize_poly.comp hm)
  exact replacement_poly.prod (hr.fst'.snd'.snd'.fst'.fst'.prod (permittedEdges_poly.comp (hn.prod hr)))

abbrev finishEnc := encPair matrixEncoding bundleEnc

theorem tests_poly :
    ComputableInPolyTime (fun p : MatrixInput × Bundle => tests p.1 p.2)
      finishEnc (encList Price.sourceEnc) := by
  have hm := fst matrixEncoding bundleEnc
  have hb := (snd matrixEncoding bundleEnc).snd'.snd'
  exact mapWith source_poly (hm.prod hb.snd') (indexed_poly.comp hb.fst')

attribute [local irreducible] tests Price.run

theorem finishTour_poly : ComputableInPolyTime finishTour finishEnc natEncoding := by
  have hm := fst matrixEncoding bundleEnc
  have hf := (snd matrixEncoding bundleEnc).snd'.snd'.snd'
  exact Price.run_poly.comp (hm.prod (hf.prod tests_poly))

end Reservations.ShiftMachine
