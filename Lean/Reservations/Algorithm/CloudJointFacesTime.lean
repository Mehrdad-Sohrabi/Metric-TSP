import CloudJointFacesBridge
import CloudJointFacesAuto
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Running time of the bridge comparison using the two deficit sums -/
namespace Reservations.Paper.Cable.Pins
open MetricTSP SmallCut Flex Market Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1500000
set_option maxRecDepth 10100
abbrev spendCode := encPair localCode linksCode
abbrev compareCode := encPair contactCode nodeCode

section
attribute [local irreducible] encBits encPair encList encRat encUnary encNat edgeEntry edgePairs marked

theorem unseen_poly :
    ComputableInPolyTime (fun p : Rows × Index => unseen p.1 p.2)
      (encPair linksCode indexCode) encBool := by
  have l := fst linksCode indexCode
  have e := snd linksCode indexCode
  exact bool_not.comp (bool_or' (contains l e) (contains l (e.snd'.prod e.fst')))

theorem entryOff_poly :
    ComputableInPolyTime (fun p : (Survey × Rows) × Index =>
      entryOff p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair spendCode positionCode) encRat := by
  have p := fst spendCode positionCode
  have e := snd spendCode positionCode
  have v := p.fst'.fst'
  have x := SmallCut.edge_poly v.fst' v.snd'.snd' e.fst' e.snd'
  have a := acrossRow_poly.comp (p.fst'.snd'.prod e)
  have tag := (unary_to_binary.comp e.fst').prod (unary_to_binary.comp e.snd')
  exact ite' (bool_and' a (unseen_poly.comp (p.snd'.prod tag))) x (const 0)

attribute [local irreducible] unseen entryOff
theorem deficit_poly :
    ComputableInPolyTime (fun p : Contact × City => deficit p.1 p.2)
      compareCode encRat := by
  have w := fst contactCode nodeCode
  have v := w.fst'.fst'
  have labels := marked_poly.comp w
  have test := w.fst'.snd'.fst'.prod (w.fst'.snd'.snd'.prod (snd contactCode nodeCode))
  have e := SmallCut.pairs_poly.comp v.fst'
  exact rationalSum_poly.comp (mapWith entryOff_poly ((v.prod test).prod labels) e)

theorem survived_poly :
    ComputableInPolyTime (fun p : Contact × City => survived p.1 p.2)
      compareCode encBool := by
  have w := fst contactCode nodeCode
  have v := w.fst'.fst'
  have labels := marked_poly.comp w
  have test := w.fst'.snd'.fst'.prod (w.fst'.snd'.snd'.prod (snd contactCode nodeCode))
  have ps := prices_poly.comp (v.prod test)
  have off := unseen_poly.comp ((fst linksCode quoteCode).prod (snd linksCode quoteCode).snd')
  exact (listIsEmpty' quoteCode).comp (filterWith off labels ps)

attribute [local irreducible] deficit survived
theorem moveRight_poly :
    ComputableInPolyTime moveRight occupiedCode encBool := by
  have p := (fst portCode Board.stripCode).snd'.snd'.snd'
  have a := p.snd'.fst'.prod p.fst'
  have b := p.snd'.snd'.prod p.fst'
  have cmp := rat_le' (deficit_poly.comp b) (deficit_poly.comp a)
  exact bool_and' (bool_not.comp (survived_poly.comp a))
    (bool_or' (survived_poly.comp b) cmp)
end
end Reservations.Paper.Cable.Pins
#print axioms Reservations.Paper.Cable.Pins.moveRight_poly
