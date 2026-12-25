import CloudJointRefundKeep
import CloudJointRefundDataTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for all predecessor queries -/
namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP OldRows Flex Flex.Measure Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 10200

section
attribute [local irreducible] encRat encNat encList encPair encBool encUnary eligible
  current price Due.limit OldRows.sequence OldRows.lower Market.vertices precedes cut

theorem query_poly :
    ComputableInPolyTime (fun x : (Input × Sample) × Index => query x.1.1 x.1.2 x.2)
      caseEdgeCode treeCode := by
  have p := fst caseCode indexCode
  have r := p.fst'.fst'.fst'.snd'
  have s := p.snd'
  have a := p.fst'.fst'.fst'.fst'
  have vs := Market.vertices_poly.comp a.fst'.fst'.fst'
  have cap := Due.limit_poly.comp ((price_poly.comp s).prod r)
  have g := a.fst'.fst'.prod (sequence_poly.comp a.snd')
  have low := OldRows.lower_poly.comp ((g.prod s).prod cap)
  have now := current_poly.comp (p.fst'.fst'.snd'.prod s)
  have init := (listAppend indexCode).comp (low.prod now)
  have prev := filterWith precedes_poly (a.prod (snd caseCode indexCode)) (eligible_poly.comp p)
  exact vs.prod ((listAppend indexCode).comp (init.prod prev))

attribute [local irreducible] query

theorem accept_poly :
    ComputableInPolyTime (fun x : (Input × Sample) × Index => accept x.1.1 x.1.2 x.2)
      caseEdgeCode encBool := by
  have e := snd caseCode indexCode
  have seen := layer_poly.comp (query_poly.prod (e.fst'.prod e.fst'))
  exact bool_not.comp (contains seen e.snd')

attribute [local irreducible] accept

theorem kept_poly :
    ComputableInPolyTime (fun x : Input × Sample => kept x.1 x.2)
      caseCode linksCode :=
  filterWith accept_poly id' eligible_poly

attribute [local irreducible] kept

theorem missed_poly :
    ComputableInPolyTime (fun x : Input × Sample => missed x.1 x.2)
      caseCode linksCode :=
  keepBase_poly.comp (cut_poly.prod kept_poly)

attribute [local irreducible] missed sites

theorem rejects_poly : ComputableInPolyTime rejects inputCode linksCode :=
  flatMapWith missed_poly id' (sites_poly.comp (id' (encIn:=inputCode)).fst'.fst'.fst')

end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.Ready.removed_spec
#print axioms Reservations.Paper.Cable.Mate.Refund.rejects_poly
