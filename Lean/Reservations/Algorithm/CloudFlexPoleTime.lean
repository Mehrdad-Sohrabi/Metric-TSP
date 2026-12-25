import CloudFlexPole
import CloudFlexTreeTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Binary certificate for the pole selection and all corresponding inputs
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1800000

abbrev rowCode := encPair nodeCode encRat
abbrev signalsCode := encList (encPair sidesCode (encList rowCode))
abbrev dataCode := encPair signalsCode (encPair cutsCode splitCode)
abbrev selectCode := encPair (encPair encUnary treeCode) nodesCode
abbrev bundleCode := encPair selectCode signalsCode
abbrev inclusionCode := encPair encUnary nodeCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem fit_poly : ComputableInPolyTime
    (fun p : (ℕ × Cell) × Cell => contained p.1.1 p.1.2 p.2)
    (encPair inclusionCode nodeCode) encBool := by
  have ha := fst nodeCode encNat
  have hi := snd nodeCode encNat
  have hp := fst inclusionCode nodeCode
  have hb := snd inclusionCode nodeCode
  have hl := filterWith (contains ha hi) hp.snd' (binary_range.comp hp.fst')
  have ht := filterWith (bool_not.comp (contains ha hi)) hb hl
  exact (listIsEmpty' encNat).comp ht

attribute [local irreducible] contained

theorem equalCity_poly : ComputableInPolyTime
    (fun p : (ℕ × Cell) × Cell => equalCity p.1.1 p.1.2 p.2)
    (encPair inclusionCode nodeCode) encBool := by
  have hp := fst inclusionCode nodeCode
  have hq := snd inclusionCode nodeCode
  exact bool_and' fit_poly (fit_poly.comp ((hp.fst'.prod hq).prod hp.snd'))

attribute [local irreducible] equalCity

theorem selected_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × Tree) × Cells) × Split => selected p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair selectCode splitCode) encBool := by
  have hp := fst selectCode splitCode
  have ht := snd selectCode splitCode
  have hn := hp.fst'.fst'
  have hl := hp.snd'
  have hd := listGetD_binary (encA:=nodeCode) [] hp.fst'.snd'.fst' ht.fst'.fst'
  have hit := filterWith equalCity_poly (hn.prod hd) hl
  have hx := fst inclusionCode nodeCode
  have hy := snd inclusionCode nodeCode
  have hf := fit_poly.comp ((hx.fst'.prod hy).prod hx.snd')
  have other := filterWith hf (hn.prod ht.snd'.snd') hl
  have empty := listIsEmpty' nodeCode
  have hc := (length_list nodeCode).comp hl
  exact bool_or' (hc.bne (const 2)) (bool_and'
    (bool_not.comp (empty.comp hit)) (bool_not.comp (empty.comp other)))

attribute [local irreducible] selected

theorem options_poly :
    ComputableInPolyTime (fun p : (ℕ × Tree) × Cells => options p.1.1 p.1.2 p.2)
      selectCode cutsCode :=
  filterWith selected_poly id' (cuts_poly.comp (fst (encPair encUnary treeCode) nodesCode).snd')

attribute [local irreducible] options cuts

theorem bundle_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × Tree) × Cells) × List Signal => bundle p.1.1.1 p.1.1.2 p.1.2 p.2)
      bundleCode (encList dataCode) := by
  have hpair := fst (encPair signalsCode cutsCode) splitCode
  have ht := snd (encPair signalsCode cutsCode) splitCode
  have hp := fst selectCode signalsCode
  have hx := snd selectCode signalsCode
  have hl := cuts_poly.comp hp.fst'.snd'
  exact mapWith (hpair.fst'.prod (hpair.snd'.prod ht)) (hx.prod hl) (options_poly.comp hp)
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.bundle_poly
