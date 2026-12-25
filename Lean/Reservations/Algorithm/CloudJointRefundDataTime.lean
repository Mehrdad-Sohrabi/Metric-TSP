import CloudJointRefundData
import CloudJointRefundRankTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Running time for band selection and exclusion records -/
namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP OldRows Flex Flex.Measure Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 10200

abbrev waivedCode := encList (encPair encRat indexCode)
abbrev inputCode := encPair (encPair baseCode forestCode) waivedCode
abbrev caseCode := encPair inputCode sampleCode
abbrev caseEdgeCode := encPair caseCode indexCode
abbrev checkCode := encPair programCode sampleCode

section
attribute [local irreducible] encRat encNat encList encPair encBool encUnary
  price time amount OldRows.arranged OldRows.sequence Due.selected Due.limit mirror

theorem selected_poly :
    ComputableInPolyTime (fun x : Program × Sample => selected x.1 x.2)
      checkCode encBool := by
  have a := fst programCode sampleCode
  have i := (snd programCode sampleCode).fst'.fst'.fst'
  exact Due.selected_poly.comp (listGetD_binary (encA:=evaluationCode) default
    (arranged_poly.comp a.snd') i)

theorem sites_poly : ComputableInPolyTime sites programCode samplesCode :=
  filterWith selected_poly id' (sequence_poly.comp (snd firstCode OldRows.sourcesCode))

theorem hits_poly :
    ComputableInPolyTime (fun x : (Program × Sample) × Index => hits x.1.1 x.1.2 x.2)
      (encPair checkCode indexCode) encBool := by
  have x := fst checkCode indexCode
  have e := snd checkCode indexCode
  have c := amount_poly.comp (x.fst'.prod e)
  exact bool_and' (rat_le' (price_poly.comp x.snd') c) (rat_lt' c x.snd'.fst'.snd'.fst')

theorem early_poly :
    ComputableInPolyTime (fun x : (Input × Sample) × Index => early x.1.1 x.1.2 x.2)
      caseEdgeCode encBool := by
  have p := fst caseCode indexCode
  have b := p.fst'.fst'.fst'
  have g := b.fst'.prod (snd caseCode indexCode)
  have cap := Due.limit_poly.comp ((price_poly.comp p.snd').prod b.snd')
  exact bool_and' (decide_eq' (time_poly.comp g) (const 0)) (rat_lt' (amount_poly.comp g) cap)

attribute [local irreducible] hits early

theorem relevant_poly :
    ComputableInPolyTime (fun x : (Input × Sample) × Index => relevant x.1.1 x.1.2 x.2)
      caseEdgeCode encBool := by
  have p := fst caseCode indexCode
  have x := p.fst'.fst'.fst'.fst'.prod p.snd'
  exact bool_and' (hits_poly.comp (x.prod (snd caseCode indexCode))) (bool_not.comp early_poly)

theorem cut_poly : ComputableInPolyTime (fun x : Input × Sample => cut x.1 x.2)
    caseCode linksCode :=
  filterWith relevant_poly id'
    (MarkerBuild.mirror_poly.comp (fst inputCode sampleCode).fst'.fst'.fst'.fst'.snd')

theorem omitted_poly : ComputableInPolyTime (fun x : Input × Sample => omitted x.1 x.2)
    caseCode linksCode := by
  have test := decide_eq' (snd encRat (encPair encRat indexCode)).fst'
    (fst encRat (encPair encRat indexCode))
  have es := filterWith test (price_poly.comp (snd inputCode sampleCode))
    (fst inputCode sampleCode).snd'
  exact MarkerBuild.mirror_poly.comp ((ComputableInPolyTime.map (snd encRat indexCode)).comp es)

attribute [local irreducible] cut omitted

theorem eligible_poly :
    ComputableInPolyTime (fun x : Input × Sample => eligible x.1 x.2)
      caseCode linksCode :=
  keepBase_poly.comp (cut_poly.prod omitted_poly)

end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.eligible_poly
