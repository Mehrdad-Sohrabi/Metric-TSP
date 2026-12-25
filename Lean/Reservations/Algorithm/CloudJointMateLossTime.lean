import CloudJointMateLoss
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for piece losses -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 10700

abbrev zoneArc := encPair zoneInput sidesCode
abbrev zoneEdges := encPair zoneArc positionCode
abbrev zoneBudget := encPair zoneInput nodesCode

section
attribute [local irreducible] encPair encRat encNat encUnary encList encBool
  available Due.limit PathBoard.search Due.points equalCity distinctCells Measure.border
  acrossRow edgeEntry

theorem roads_poly :
    ComputableInPolyTime (fun p : Due.Trial × Due.Zone => roads p.1 p.2)
      zoneInput linksCode := by
  have b := fst Due.trialCode Due.zoneCode
  have z := snd Due.trialCode Due.zoneCode
  have vs := binary_range.comp b.fst'.fst'.fst'.fst'
  have nil : ComputableInPolyTime (fun _ : Due.Trial × Due.Zone => ([] : Cell)) zoneInput nodeCode := const []
  have job := z.fst'.prod (vs.prod nil)
  exact available_poly.comp ((b.fst'.fst'.prod job).prod z.fst')

attribute [local irreducible] roads

theorem children_poly :
    ComputableInPolyTime (fun p : Due.Trial × Due.Zone => children p.1 p.2)
      zoneInput nodesCode := by
  have n := (fst Due.trialCode Due.zoneCode).fst'.fst'.fst'.fst'
  have seed := Due.points_poly.comp (n.prod (snd Due.trialCode Due.zoneCode).snd')
  exact mapWith PathBoard.search_poly (n.prod roads_poly) seed

attribute [local irreducible] children

theorem delayed_poly :
    ComputableInPolyTime (fun x : ((Due.Trial × Due.Zone) × Cell × Cell) × Index =>
      delayed x.1.1.1 x.1.1.2 x.1.2 x.2) zoneEdges encBool := by
  have p := fst zoneArc positionCode
  have b := p.fst'.fst'
  have a := b.fst'.fst'.fst'
  have e := snd zoneArc positionCode
  have cutoff := Due.limit_poly.comp (p.fst'.snd'.fst'.prod b.snd')
  have c := SmallCut.edge_poly a.fst' a.snd'.fst' e.fst' e.snd'
  have test := acrossRow_poly.comp (((const (0:ℚ)).prod p.snd').prod e)
  exact bool_and' test (bool_not.comp (rat_lt' c cutoff))

attribute [local irreducible] delayed

theorem penalty_poly :
    ComputableInPolyTime (fun x : (Due.Trial × Due.Zone) × Cell × Cell =>
      penalty x.1.1 x.1.2 x.2) zoneArc encRat := by
  have p := fst zoneInput sidesCode
  have g := snd zoneInput sidesCode
  have v := p.fst'.fst'.fst'.fst'
  have test := equalCity_poly.comp ((v.fst'.prod g.snd').prod g.fst')
  have sum := Measure.bill_poly (g:=fun x : (Due.Trial × Due.Zone) × Cell × Cell =>
    delayed x.1.1 x.1.2 x.2) v.fst' v.snd'.snd' delayed_poly
  exact ite' test (const 0) sum

attribute [local irreducible] penalty

theorem unique_poly :
    ComputableInPolyTime (fun x : Due.Trial × Due.Zone =>
      distinctCells x.1.1.1.1.1 (children x.1 x.2)) zoneInput nodesCode :=
  distinctCells_poly.comp ((fst Due.trialCode Due.zoneCode).fst'.fst'.fst'.fst'.prod children_poly)

theorem internal_poly :
    ComputableInPolyTime (fun x : (Due.Trial × Due.Zone) × Cell =>
      internal x.1.1 x.1.2 x.2) zoneProbe encRat := by
  have p := fst zoneProbe nodeCode
  have row := penalty_poly.comp (p.fst'.prod (p.snd'.prod (snd zoneProbe nodeCode)))
  exact rationalSum_poly.comp (mapWith row id' (unique_poly.comp (fst zoneInput nodeCode)))

attribute [local irreducible] internal

theorem demand_poly :
    ComputableInPolyTime (fun x : Due.Trial × Due.Zone => demand x.1 x.2)
      zoneInput encRat := by
  have v := (fst Due.trialCode Due.zoneCode).fst'.fst'.fst'
  have total := Measure.border_poly.comp (v.prod (snd Due.trialCode Due.zoneCode).snd')
  have inner := rationalSum_poly.comp (mapWith internal_poly id' unique_poly)
  exact rat_add' (rat_sub' total (const 2)) inner

theorem margin_poly :
    ComputableInPolyTime (fun x : Vectors × Cell => margin x.1 x.2)
      (encPair fullCode nodeCode) encRat :=
  Measure.maxPoly (rat_sub' (rat_sub' Measure.border_poly (const 2)) (const 0.045)) (const 0)

attribute [local irreducible] demand margin

theorem loss_poly :
    ComputableInPolyTime (fun x : (Due.Trial × Due.Zone) × Cells => loss x.1.1 x.1.2 x.2)
      zoneBudget encRat := by
  have p := fst zoneInput nodesCode
  have v := p.fst'.fst'.fst'.fst'
  have Y := distinctCells_poly.comp (v.fst'.prod (snd zoneInput nodesCode))
  have bill := rationalSum_poly.comp (mapWith margin_poly v Y)
  exact rat_add' (rat_mul' (const 1.10) (demand_poly.comp p)) (rat_mul' (const 0.55) bill)

end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.loss_spec
#print axioms Reservations.Paper.Cable.Mate.loss_poly
