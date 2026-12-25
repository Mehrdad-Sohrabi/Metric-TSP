import CloudJointTreeCut
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The input tree supplies the full forest and each per-band strip -/
namespace Reservations.Paper.Cable.OldRows
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1560000
set_option maxRecDepth 10300

abbrev kitDataCode := encPair fullCode (encPair linksCode ruleCode)
abbrev blockCode := encPair indexCode (encPair encRat encRat)
abbrev scanCode := encPair fullCode (encPair listCode encRat)
abbrev limitCode := encPair kitDataCode encRat
abbrev stripCode := encPair kitDataCode sampleCode

section
attribute [local irreducible] encNat encList encBits encUnary encRat encPair encBool
attribute [local irreducible] Receipt.tariff Receipt.price hit

theorem blocked_poly :
    ComputableInPolyTime (fun x : (Index × ℚ × ℚ) × Line =>
      blocked x.1.1 x.1.2.1 x.1.2.2 x.2) (encPair blockCode lineCode) encBool := by
  have p := fst blockCode lineCode
  have row := (snd blockCode lineCode).fst'
  have top := row.fst'.snd'.fst'
  have sides := row.snd'.fst'.fst'
  have a := hit_poly.comp (sides.fst'.prod p.fst')
  have b := hit_poly.comp (sides.snd'.prod p.fst')
  have cmp := bool_and' (rat_lt' p.snd'.fst' top) (rat_le' p.snd'.snd' top)
  refine (bool_and' cmp (bool_or' a b)).of_enc_eq fun _ => ?_
  simp only [blocked, Function.comp_apply]

theorem clear_poly :
    ComputableInPolyTime (fun x : (Vectors × List Line × ℚ) × Index =>
      clear x.1.1 x.1.2.1 x.1.2.2 x.2) (encPair scanCode indexCode) encBool := by
  have p := fst scanCode indexCode
  have e := snd scanCode indexCode
  have price := Receipt.price_poly.comp ((Receipt.tariff_poly.comp p.fst').prod e)
  have req := e.prod (price.prod p.snd'.snd')
  refine ((listIsEmpty' lineCode).comp (filterWith blocked_poly req p.snd'.fst')).of_enc_eq
    fun _ => ?_
  simp only [clear, Function.comp_apply]

attribute [local irreducible] clear
theorem root_poly : ComputableInPolyTime root kitDataCode linksCode := by
  have v := fst fullCode (encPair linksCode ruleCode)
  have r := snd fullCode (encPair linksCode ruleCode)
  exact filterWith clear_poly (v.prod (r.snd'.snd'.prod (const 0))) r.fst'

theorem retained_poly :
    ComputableInPolyTime (fun x : (Vectors × List Line × ℚ) × Index =>
      retained x.1.1 x.1.2.1 x.1.2.2 x.2) (encPair scanCode indexCode) encBool := by
  have p := fst scanCode indexCode
  have e := snd scanCode indexCode
  have price := Receipt.price_poly.comp ((Receipt.tariff_poly.comp p.fst').prod e)
  exact bool_and' (rat_lt' price p.snd'.snd') clear_poly

attribute [local irreducible] retained mirror
theorem forest_poly : ComputableInPolyTime (fun x : KitData × ℚ => forest x.1 x.2)
    limitCode linksCode := by
  have p := fst kitDataCode encRat
  have k := snd kitDataCode encRat
  have args := p.fst'.prod (p.snd'.snd'.snd'.prod k)
  have test := filterWith retained_poly args p.snd'.fst'
  refine (MarkerBuild.mirror_poly.comp test).of_enc_eq fun x => ?_
  simp only [forest,Function.comp_apply]

attribute [local irreducible] forest
theorem strip_poly (h : ℚ) :
    ComputableInPolyTime (fun x : KitData × Sample => strip h x.1 x.2)
      stripCode Board.stripCode := by
  have p := fst kitDataCode sampleCode
  have a := (snd kitDataCode sampleCode).fst'
  have k := a.snd'.fst'
  have base := rat_mul' (const ((1+Column.u)*(1+h)/Column.mu)) k
  have t := (Market.vertices_poly.comp p.fst'.fst').prod (forest_poly.comp (p.prod k))
  exact a.fst'.snd'.prod (t.prod (forest_poly.comp (p.prod base)))
end

end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.strip_poly
#print axioms Reservations.Paper.Cable.OldRows.root_poly
