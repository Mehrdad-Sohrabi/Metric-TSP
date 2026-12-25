import Shift.Reserve

/-! # Polynomial time of the synchronous reservation rounds -/
namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair cross Price.uses

abbrev pairDataEnc := encPair edgesEncoding tableEnc

theorem outside_poly :
    ComputableInPolyTime (fun p : LabelsRow × Prim.Pair => outside p.1 p.2)
      (encPair labelsRowEnc Price.pairEnc) encBool := by
  have hr := fst labelsRowEnc Price.pairEnc
  have he := snd labelsRowEnc Price.pairEnc
  have hu := hr.fst'.snd'.snd'.fst'.fst'
  have hc := cross_poly.comp (hu.prod he)
  have hl := (ComputableInPolyTime.cons Price.pairEnc).comp (hr.snd'.fst'.prod (const []))
  exact bool_and' hc (bool_not.comp (Price.uses_poly.comp (hl.prod he)))

theorem forecast_poly :
    ComputableInPolyTime (fun p : Edges × LabelsRow => forecast p.1 p.2)
      (encPair edgesEncoding labelsRowEnc) Price.pairEnc := by
  have he := fst edgesEncoding labelsRowEnc
  have hr := snd edgesEncoding labelsRowEnc
  have hl := (length_list Price.pairEnc).comp (filterWith outside_poly hr he)
  have hb := (unary_mod' hl (const 2)).beq (const 1)
  exact (ComputableInPolyTime.ite hb hr.snd'.fst' hr.snd'.snd'.fst').of_enc_eq fun p => by
    simp only [Function.comp_apply,forecast,beq_iff_eq]

theorem project_poly : ComputableInPolyTime (fun p : Edges × Edges => project p.1 p.2)
    (encPair edgesEncoding edgesEncoding) edgesEncoding :=
  filterWith (bool_not.comp Price.uses_poly) (snd edgesEncoding edgesEncoding)
    (fst edgesEncoding edgesEncoding)

attribute [local irreducible] forecast

theorem pass_poly :
    ComputableInPolyTime (fun p : PairData × Edges => pass p.1 p.2)
      (encPair pairDataEnc edgesEncoding) edgesEncoding := by
  have hp := fst pairDataEnc edgesEncoding
  have hh := mapWith forecast_poly (snd pairDataEnc edgesEncoding) hp.snd'
  exact project_poly.comp (hp.fst'.prod hh)

theorem reserve_poly : ComputableInPolyTime reserve pairDataEnc edgesEncoding := by
  have he := fst edgesEncoding tableEnc
  have hk := (length_list Price.pairEnc).comp he
  have hz := project_poly.comp (he.prod (const []))
  exact iterateWithInput_of_bounded_growth (step := pass) hk hz pass_poly
    (growth := fun p => (edgesEncoding p.1).length)
    ⟨he.polyBounded_length,fun _ _ =>
      (length_encList_sublist Price.pairEnc List.filter_sublist).trans (Nat.le_add_left _ _)⟩

end Reservations.ShiftMachine
