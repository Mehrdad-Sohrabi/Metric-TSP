import CloudJointRefundKeepTime
import CloudJointRefundLocal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for retained ordinary and supplemental labels -/
namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP OldRows Flex Flex.Measure Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 10200

abbrev lookupCode := encPair inputCode indexCode
abbrev referenceCode := encPair inputCode linksCode
abbrev sightCode := encPair referenceCode indexCode

section
attribute [local irreducible] encList encPair encNat encUnary encBool encRat
  OldRows.sequence mirror hits early sites time rejects buy

theorem insideWindow_poly :
    ComputableInPolyTime (fun x : (Input × Index) × Sample => insideWindow x.1.1 x.1.2 x.2)
      (encPair lookupCode sampleCode) encBool := by
  have p := fst lookupCode sampleCode
  have s := snd lookupCode sampleCode
  have a := p.fst'.fst'.fst'.fst'
  exact bool_and' (hits_poly.comp ((a.prod s).prod p.snd'))
    (early_poly.comp ((p.fst'.prod s).prod p.snd'))

attribute [local irreducible] insideWindow

theorem safe_poly :
    ComputableInPolyTime (fun x : Input × Index => safe x.1 x.2)
      lookupCode encBool := by
  have a := (fst inputCode indexCode).fst'.fst'.fst'
  have terms := filterWith insideWindow_poly id' (sites_poly.comp a)
  exact bool_not.comp ((listIsEmpty' sampleCode).comp terms)

attribute [local irreducible] safe

theorem retained_poly :
    ComputableInPolyTime (fun x : Input × Rows => retained x.1 x.2)
      referenceCode linksCode :=
  filterWith safe_poly (fst inputCode linksCode) (snd inputCode linksCode)

theorem openSite_poly :
    ComputableInPolyTime (fun x : Forest × Sample => openSite x.1 x.2)
      (encPair forestCode sampleCode) encBool := by
  have js := (ComputableInPolyTime.map (id' (encIn:=contactCode)).snd'.fst').comp
    (fst forestCode sampleCode)
  exact bool_not.comp (contains js (snd forestCode sampleCode).fst'.fst'.fst')

attribute [local irreducible] openSite

theorem usual_poly : ComputableInPolyTime usual inputCode samplesCode := by
  have g := (id' (encIn:=inputCode)).fst'
  exact filterWith openSite_poly g.snd' (sequence_poly.comp g.fst'.fst'.snd')

attribute [local irreducible] usual

theorem renewed_poly :
    ComputableInPolyTime (fun x : Input × Index => renewed x.1 x.2)
      lookupCode encBool := by
  have b := fst inputCode indexCode
  have step := time_poly.comp (b.fst'.fst'.fst'.prod (snd inputCode indexCode))
  have label := binary_add' (id' (encIn:=sampleCode)).fst'.fst'.fst' (const 1)
  exact contains ((ComputableInPolyTime.map label).comp (usual_poly.comp b)) step

attribute [local irreducible] renewed

theorem standing_poly :
    ComputableInPolyTime (fun x : (Input × Rows) × Index => standing x.1.1 x.1.2 x.2)
      sightCode encBool := by
  have g := fst referenceCode indexCode
  have e := snd referenceCode indexCode
  have lookup := g.fst'.prod e
  have left := bool_and' (contains (MarkerBuild.mirror_poly.comp g.snd') e)
    (bool_not.comp (safe_poly.comp lookup))
  have right := bool_and' (bool_not.comp (contains (rejects_poly.comp g.fst') e))
    (bool_not.comp (renewed_poly.comp lookup))
  exact bool_and' left right

theorem supplement_poly : ComputableInPolyTime supplement inputCode linksCode := by
  have g := (id' (encIn:=inputCode)).fst'
  exact flatMapWith (MarkerBuild.mirror_poly.comp buy_poly.snd'.snd'.snd'.snd'.snd')
    (g.fst'.fst'.prod g.snd') usual_poly

end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.standing_poly
#print axioms Reservations.Paper.Cable.Mate.Refund.supplement_poly
