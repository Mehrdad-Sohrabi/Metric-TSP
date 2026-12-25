import CloudJointRefundReady
import CloudJointRefundDataTime
import CloudFlexStaticPreTime
import CloudWallEntryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time for all ordinary attachment exclusions. -/
namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP OldRows Flex Flex.Measure Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2000000
set_option maxRecDepth 10500

abbrev contactTrial := encPair Due.trialCode Due.entryCode

section
attribute [local irreducible] encRat encList encPair encUnary encBool encNat
  OldRows.sequence OldRows.prior PathBoard.span hit time Due.entries indices

theorem position_poly :
    ComputableInPolyTime (fun p : Due.Trial × Due.Entry => position p.1 p.2)
      contactTrial sampleCode := by
  have q := id' (encIn:=contactTrial)
  exact listGetD_binary (encA:=sampleCode) default (OldRows.sequence_poly.comp q.fst'.fst'.snd')
    q.snd'.fst'.fst'.snd'.fst'

attribute [local irreducible] position

theorem territory_poly :
    ComputableInPolyTime (fun p : Due.Trial × Due.Entry => territory p.1 p.2)
      contactTrial nodeCode := by
  have q := id' (encIn:=contactTrial)
  have a := q.fst'.fst'
  have v := a.fst'.fst'
  have g := OldRows.prior_poly.comp ((v.prod (OldRows.sequence_poly.comp a.snd')).prod position_poly)
  exact PathBoard.span_poly.comp ((v.fst'.prod g).prod q.snd'.snd'.fst'.fst')

attribute [local irreducible] territory

theorem bypassed_poly :
    ComputableInPolyTime (fun p : (Due.Trial × Due.Entry) × Index => bypassed p.1.1 p.1.2 p.2)
      (encPair contactTrial indexCode) encBool := by
  have q := fst contactTrial indexCode
  have e := snd contactTrial indexCode
  have t := time_poly.comp (q.fst'.fst'.prod e)
  have check := decide_eq' t (binary_add' q.snd'.fst'.fst'.snd'.fst' (const 1))
  have cross := hit_poly.comp ((territory_poly.comp q).prod e)
  exact bool_and' (bool_and' q.snd'.snd'.snd'.snd'.fst' check) cross

attribute [local irreducible] bypassed

theorem denials_poly :
    ComputableInPolyTime (fun p : Due.Trial × Due.Entry => denials p.1 p.2)
      contactTrial waivedCode := by
  have q := id' (encIn:=contactTrial)
  have all := indices_poly.comp q.fst'.fst'.fst'.fst'.fst'
  exact mapWith (id' (encIn:=encPair encRat indexCode)) q.snd'.fst'.fst'.fst'
    (filterWith bypassed_poly id' all)

attribute [local irreducible] denials

theorem make_poly :
    ComputableInPolyTime (fun p : Due.Trial × Forest => make p.1 p.2)
      (encPair Due.trialCode forestCode) inputCode := by
  have q := id' (encIn:=encPair Due.trialCode forestCode)
  exact q.prod (flatMapWith denials_poly q.fst' (Due.entries_poly.comp q.fst'))
end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.make_poly
