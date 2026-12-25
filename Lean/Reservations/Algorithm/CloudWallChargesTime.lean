import CloudWallTraceTime
import CloudWallCharges
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time for the table of lesser shares by opposite source. -/
namespace Reservations.Paper.Proposals.Site
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1700000
set_option maxRecDepth 6700

abbrev OfferInput := Base × Cell × Cell × Cell
abbrev offerInputCode := encPair baseCode (encPair nodeCode sidesCode)

section
attribute [local irreducible] encNat encRat encUnary encList encPair rowShare terrain equalCity

theorem normal_poly :
    ComputableInPolyTime (fun p : Graph × Cell => normal p.1 p.2)
      (encPair graphCode nodeCode) encRat := by
  have n := (fst graphCode nodeCode).fst'
  have eq := equalCity_poly.comp ((n.prod (snd graphCode nodeCode)).prod (binary_range.comp n))
  have e := ComputableInPolyTime.ite eq (const 0) terrain_poly
  have t := rat_mul' (const 154) e
  exact (ite_decide (rat_le' (const 1) t) (const 1) t).of_enc_eq
    (fun _ => by simp only [normal,min_def,Function.comp_def])

attribute [local irreducible] normal

theorem partialShare_poly :
    ComputableInPolyTime
      (fun p : OfferInput × InputRow =>
        partialShare p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair offerInputCode inputRowCode) rowCode := by
  have p := fst offerInputCode inputRowCode
  have v := snd offerInputCode inputRowCode
  have a := p.fst'.prod v
  have d := p.snd'.fst'
  have z := normal_poly.comp (p.fst'.fst'.fst'.prod d)
  have b := rat_div' (rowShare_poly.comp (a.prod (d.prod p.snd'.snd'.fst'))) z
  have c := rat_div' (rowShare_poly.comp (a.prod (d.prod p.snd'.snd'.snd'))) z
  exact (v.fst'.snd'.prod (ite_decide (rat_le' b c) b c)).of_enc_eq
    (fun _ => by simp only [partialShare,min_def,Function.comp_def])

attribute [local irreducible] partialShare

theorem sharesAt_poly :
    ComputableInPolyTime
      (fun p : OfferInput × List InputRow =>
        sharesAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair offerInputCode inputRowsCode) (encList rowCode) :=
  mapWith partialShare_poly (fst offerInputCode inputRowsCode) (snd offerInputCode inputRowsCode)

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.sharesAt_poly
