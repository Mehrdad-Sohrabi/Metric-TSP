import CloudWallAction
import CloudJointProbeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The graph used by both reconnection searches is computed by filters
and two passes to list reverse orientations. -/
namespace Reservations.Paper.Due
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500

abbrev citeCode := encPair tableCode entryCode
abbrev windowCode := encPair citeCode linksCode
abbrev liveCode := encPair windowCode linksCode
abbrev travelCode := encPair (encPair PathBoard.dataCode indexCode) indexCode

section
attribute [local irreducible] encPair encList encNat encBool encUnary encRat
attribute [local irreducible] sameLevel timely linkOf mirror PathBoard.search

theorem cited_poly : ComputableInPolyTime (fun p : Entry × Entry => cited p.1 p.2)
    (encPair entryCode entryCode) encBool := by
  have t := fst entryCode entryCode
  exact bool_and' sameLevel_poly
    (timely_poly.comp (t.fst'.snd'.fst'.prod (snd entryCode entryCode)))

attribute [local irreducible] cited

theorem allCited_poly : ComputableInPolyTime
    (fun p : List Entry × Entry => allCited p.1 p.2) citeCode linksCode := by
  have xs := filterWith cited_poly (snd tableCode entryCode) (fst tableCode entryCode)
  exact MarkerBuild.mirror_poly.comp ((ComputableInPolyTime.map linkOf_poly).comp xs)

attribute [local irreducible] allCited

theorem windowRows_poly : ComputableInPolyTime
    (fun p : (List Entry × Entry) × Rows => windowRows p.1.1 p.1.2 p.2)
    windowCode linksCode := by
  have seen := contains (fst linksCode indexCode) (snd linksCode indexCode)
  exact filterWith seen (allCited_poly.comp (fst citeCode linksCode))
    (MarkerBuild.mirror_poly.comp (snd citeCode linksCode))

attribute [local irreducible] windowRows

theorem liveGraph_poly : ComputableInPolyTime
    (fun p : ((List Entry × Entry) × Rows) × Rows => liveGraph p.1.1.1 p.1.1.2 p.1.2 p.2)
    liveCode linksCode := by
  have p := fst windowCode linksCode
  have g := windowRows_poly.comp (p.fst'.prod (snd windowCode linksCode))
  have ys := (listAppend indexCode).comp (p.snd'.prod g)
  have nonloop := bool_not.comp (decide_eq' (fst encNat encNat) (snd encNat encNat))
  exact (ComputableInPolyTime.filter nonloop).comp ys

theorem travel_poly : ComputableInPolyTime
    (fun p : ((ℕ × Rows) × Index) × Index => travel p.1.1.1 p.1.1.2 p.1.2 p.2)
    travelCode encBool := by
  have p := id' (encIn:=travelCode)
  have g := p.fst'.fst'
  have x := p.fst'.snd'
  have left := PathBoard.search_poly.comp (g.prod x.fst')
  have right := PathBoard.search_poly.comp (g.prod x.snd')
  have a := p.snd'.fst'
  have b := p.snd'.snd'
  exact bool_or' (bool_and' (contains left a) (contains right b))
    (bool_and' (contains left b) (contains right a))
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.liveGraph_poly
#print axioms Reservations.Paper.Due.travel_poly
