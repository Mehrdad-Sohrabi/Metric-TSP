import CloudWallCutoff
import CloudFlexStepsTime
import CloudWallScanTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Time bound for running minima and weighted visits in the site walk. -/
namespace Reservations.Paper.Proposals.Site
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400

abbrev pathCode := encPair stepsCode nodeCode
abbrev walkCode := encPair graphCode pathCode
abbrev chargeCode := encPair walkCode (encPair nodeCode encRat)

section
attribute [local irreducible] encNat encRat encUnary encList encPair contained overlaps minus
  crossing mass terrain best move

theorem stepAt_poly :
    ComputableInPolyTime (fun p : (Graph × Path) × ℕ => stepAt p.1.1.1 p.1.2 p.2)
      (encPair walkCode encUnary) nodeCode := by
  have p := fst walkCode encUnary
  exact traceStep_poly.comp (((p.fst'.fst'.prod p.snd'.fst').prod p.snd'.snd').prod
    (snd walkCode encUnary))

attribute [local irreducible] stepAt

theorem tolls_poly :
    ComputableInPolyTime (fun p : (Graph × Path) × ℕ => tolls p.1.1 p.1.2 p.2)
      (encPair walkCode encUnary) ticketsCode := by
  have p := fst walkCode encUnary
  have t := terrain_poly.comp (p.fst'.prod stepAt_poly)
  have f := (rat_neg' (rat_mul' (const 154) t)).prod
    (const (encOut:=encPair nodeCode sidesCode) ([],[],[]))
  exact mapWith f p (range.comp (unary_add' (snd walkCode encUnary) (const 1)))

theorem cutoff_poly :
    ComputableInPolyTime (fun p : (Graph × Path) × ℕ => cutoff p.1.1 p.1.2 p.2)
      (encPair walkCode encUnary) encRat :=
  rat_neg' (best_poly.comp tolls_poly).fst'

theorem depth_poly :
    ComputableInPolyTime (fun p : ℕ × Cell => depth p.1 p.2)
      (encPair encUnary nodeCode) encUnary := by
  have i := contains (fst nodeCode encNat) (snd nodeCode encNat)
  exact (length_list encNat).comp
    (filterWith i (snd encUnary nodeCode) (binary_range.comp (fst encUnary nodeCode)))

attribute [local irreducible] cutoff

theorem visit_poly :
    ComputableInPolyTime
      (fun p : ((Graph × Path) × Cell × ℚ) × ℕ =>
        visit p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair chargeCode encUnary) encRat := by
  have p := fst chargeCode encUnary
  have j := p.fst'.prod (snd chargeCode encUnary)
  have h := equalCity_poly.comp ((p.fst'.fst'.fst'.prod (stepAt_poly.comp j)).prod p.snd'.fst')
  have t := cutoff_poly.comp j
  have z := ite_decide (rat_le' (const 0) t) t (const 0)
  have v := ite_decide (rat_le' (const 1) z) (const 1) z
  exact (ComputableInPolyTime.ite h (rat_mul' p.snd'.snd' v) (const 0)).of_enc_eq
    (fun _ => by simp only [visit,min_def,max_def,Function.comp_def])

attribute [local irreducible] visit depth

theorem charge_poly :
    ComputableInPolyTime
      (fun p : (Graph × Path) × Cell × ℚ => charge p.1.1 p.1.2 p.2.1 p.2.2)
      chargeCode encRat := by
  have p := fst walkCode (encPair nodeCode encRat)
  have n := depth_poly.comp (p.fst'.fst'.prod p.snd'.snd')
  exact rationalSum_poly.comp (mapWith visit_poly id' (range.comp n))

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.charge_poly
