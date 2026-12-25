import CloudWallProfileData
import CloudWallChargesTime
import CloudSideTimeSearch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A single polynomial program, using only the same raw data as the
wall sweep, computes the effective list of scored proposals. It needs
neither prices for absent rows nor additional threshold data. -/
namespace Reservations.Paper.Proposals.Site
open Flex SmallCut Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2000000
set_option maxRecDepth 7300

abbrev Audit := Base × Marks × Volumes × List InputRow
abbrev Context := Audit × Cell × Cells

def measure (p : Context) (u : Cell × Cell) (m : Mode) : Profile :=
  let g := p.1.1.1.1
  let r := p.1.1.1.2
  let M := p.1.1.2
  let D := p.2.1
  let I := useRows g.1 r M p.1.2.1.2.1 D m p.1.2.2.2
  (u,paired g M.2 D u.1 u.2 p.2.2,sharesAt g r M D u.1 u.2 I)

def forPair (p : Context) (u : Cell × Cell) : List Profile :=
  (modes p.1.1.1.1.1).map (measure p u)

def profiles (p : Context) : List Profile :=
  (orders p.1.1.1.1.1 p.2.2).flatMap (forPair p)

def buildEntry (solver : Solver) (a : Audit) (b : Cluster) : Bundle :=
  let g := a.1.1.1
  let r := a.1.1.2
  let D := b.2.1
  let P := a.2.1
  let cash := gateAmount g.1 r P D a.2.2.1
  (((b.1,D),listedIn g.1 P.1 D,cash),SmallCut.candidates solver g.1 r D g.2,profiles (a,b.2))

def produce (solver : Solver) (p : Material) : List Scored :=
  let v := p.1.1.1
  let n := v.1
  let g := (n,v.2.2)
  let r := p.1.1.2
  let P := p.1.2.1
  let M := (p.1.2.2,P.1)
  let B := p.2.2.1
  let J := paidLinks v (identify n B p.2.2.2)
  let I := inputs n r p.2.1 J
  let a : Audit := (((g,r),M),P,amountsOf J,I)
  scan (g,r,allNodes n B) ((uniqueRecords n B).map (buildEntry solver a))

abbrev auditCode := encPair baseCode (encPair marksCode (encPair volumesCode inputRowsCode))
abbrev contextCode := encPair auditCode (encPair nodeCode nodesCode)
abbrev profilePair := encPair contextCode sidesCode

section
attribute [local irreducible] encUnary encNat encRat encPair encList modes useRows paired sharesAt
  orders listedIn gateAmount SmallCut.candidates paidLinks identify inputs amountsOf scan allNodes
  uniqueRecords

theorem measure_poly :
    ComputableInPolyTime
      (fun p : (Context × Cell × Cell) × Mode => measure p.1.1 p.1.2 p.2)
      (encPair profilePair maskCode) profileCode := by
  have p := fst profilePair maskCode
  have u := p.snd'
  have a := p.fst'.fst'
  have d := p.fst'.snd'.fst'
  have g := a.fst'.fst'.fst'
  have r := a.fst'.fst'.snd'
  have m := a.fst'.snd'
  have t := snd profilePair maskCode
  have ctl := ((g.fst'.prod r).prod m).prod (a.snd'.fst'.snd'.fst'.prod d)
  have I := useRows_poly.comp ((ctl.prod t).prod a.snd'.snd'.snd')
  have test := paired_poly.comp ((((g.prod m.snd').prod d).prod u).prod p.fst'.snd'.snd')
  have value := sharesAt_poly.comp ((a.fst'.prod (d.prod u)).prod I)
  exact u.prod (test.prod value)

attribute [local irreducible] measure

theorem forPair_poly :
    ComputableInPolyTime (fun p : Context × Cell × Cell => forPair p.1 p.2)
      profilePair (encList profileCode) := by
  have p := fst contextCode sidesCode
  exact mapWith measure_poly id' (modes_poly.comp p.fst'.fst'.fst'.fst'.fst')

attribute [local irreducible] forPair

theorem profiles_poly : ComputableInPolyTime profiles contextCode (encList profileCode) := by
  have a := fst auditCode (encPair nodeCode nodesCode)
  have h := snd auditCode (encPair nodeCode nodesCode)
  exact flatMapWith forPair_poly id' (orders_poly.comp (a.fst'.fst'.fst'.fst'.prod h.snd'))

attribute [local irreducible] profiles

variable {solver : Solver} (poly : ComputableInPolyTime solver jobEnc ratListEnc)
include poly

theorem buildEntry_poly :
    ComputableInPolyTime (fun p : Audit × Cluster => buildEntry solver p.1 p.2)
      (encPair auditCode clusterCode) bundleEnc := by
  have a := fst auditCode clusterCode
  have b := snd auditCode clusterCode
  have d := b.snd'.fst'
  have g := a.fst'.fst'.fst'
  have p := a.snd'.fst'
  have nr := g.fst'.prod a.fst'.fst'.snd'
  have removed := listedIn_poly.comp ((g.fst'.prod p.fst').prod d)
  have cash := gateAmount_poly.comp (((nr.prod p).prod d).prod a.snd'.snd'.fst')
  have sides := (SmallCut.candidates_poly poly).comp (nr.prod (d.prod g.snd'))
  have table := profiles_poly.comp (a.prod b.snd')
  exact ((b.fst'.prod d).prod (removed.prod cash)).prod (sides.prod table)

attribute [local irreducible] buildEntry

theorem produce_poly : ComputableInPolyTime (produce solver) materialCode (encList scoredCode) := by
  have a := fst featuresCode tableCode
  have t := snd featuresCode tableCode
  have p := a.snd'.fst'
  have b := t.snd'.fst'
  have v := a.fst'.fst'
  have n := v.fst'
  have g := n.prod v.snd'.snd'
  have r := a.fst'.snd'
  have m := a.snd'.snd'.prod p.fst'
  have price := identify_poly.comp ((n.prod b).prod t.snd'.snd')
  have j := paidLinks_poly.comp (v.prod price)
  have I := inputs_poly.comp (((n.prod r).prod t.fst').prod j)
  have volume := amountsOf_poly.comp j
  have ctl := ((g.prod r).prod m).prod (p.prod (volume.prod I))
  have scene := g.prod (r.prod (allNodes_poly.comp (n.prod b)))
  have entries := mapWith (buildEntry_poly poly) ctl (uniqueRecords_poly.comp (n.prod b))
  exact scan_poly.comp (scene.prod entries)

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.produce_poly
