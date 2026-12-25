import CloudWallTrace
import CloudWallCutoffTime
import CloudFlexInputTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial computation of each normalized site row. -/
namespace Reservations.Paper.Proposals.Site
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 6600

abbrev Base := (Graph × ℕ) × Priority
abbrev Origin := (Base × InputRow)
abbrev baseCode := encPair (encPair graphCode encNat) modeCode
abbrev originCode := encPair baseCode inputRowCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair siteTransitions mass charge

theorem cleared_poly :
    ComputableInPolyTime (fun p : ℕ × InputRow => cleared p.1 p.2)
      (encPair encNat inputRowCode) encBool := by
  have v := (snd encNat inputRowCode).fst'
  have r := fst encNat inputRowCode
  exact bool_or' (contains v.fst' r) (contains v.snd' r)

theorem trail_poly : ComputableInPolyTime
    (fun p : PolicyInput × InputRow => trail p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair policyCode inputRowCode) pathCode := by
  have hp := fst policyCode inputRowCode
  have hv := snd policyCode inputRowCode
  have hl := mapWith deposit_poly (hp.fst'.snd'.prod hv.fst'.snd') hv.snd'.snd'
  have hc := (hp.fst'.fst'.prod hp.snd').prod hl
  have ht := siteTransitions_poly.comp (hc.prod hv.snd'.fst')
  exact ht.prod hv.fst'.fst'

attribute [local irreducible] trail cleared

theorem rowShare_poly :
    ComputableInPolyTime
      (fun p : Origin × Cell × Cell =>
        rowShare p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair originCode sidesCode) encRat := by
  have p := fst originCode sidesCode
  have u := snd originCode sidesCode
  have g := p.fst'.fst'.fst'
  have r := p.fst'.fst'.snd'
  have v := p.snd'
  have t := trail_poly.comp (((g.fst'.prod r).prod p.fst'.snd').prod v)
  have h := cleared_poly.comp (r.prod v)
  have l := mapWith deposit_poly (r.prod v.fst'.snd') v.snd'.snd'
  have z := mass_poly.comp ((g.fst'.prod u.snd').prod l)
  exact ComputableInPolyTime.ite h (const 0)
    (charge_poly.comp ((g.prod t).prod (u.fst'.prod z)))

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.rowShare_poly
