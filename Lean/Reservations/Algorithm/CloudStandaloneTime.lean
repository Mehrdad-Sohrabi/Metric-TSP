import CloudStandaloneScore
import CloudStandaloneRecover
import CloudCoverFairAmountTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Recovering the basis coordinates and evaluating all ordinary
and mark coefficients in polynomial time. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair eval markedOn

theorem maskScore_poly :
    ComputableInPolyTime (fun x : Book × Bits => maskScore x.1 x.2)
      (encPair bookEnc nodeCode) encRat := by
  have p := fst bookEnc nodeCode
  have view := p.fst'.fst'.prod (snd bookEnc nodeCode)
  have r := snd viewEnc rowEnc
  have o := snd viewEnc ownEnc
  have bit := eval_poly.comp ((fst viewEnc rowEnc).prod r.snd'.fst')
  have a := ComputableInPolyTime.ite bit r.snd'.snd' (const 0)
  have b := ComputableInPolyTime.ite markedOn_poly o.fst'.snd' (const 0)
  exact rat_add' (rationalSum_poly.comp (mapWith a view p.snd'.fst'.fst'))
    (rationalSum_poly.comp (mapWith b view p.snd'.fst'.snd'))

theorem recoverMask_poly :
    ComputableInPolyTime (fun x : Book × Bits => recoverMask x.1 x.2)
      (encPair bookEnc nodeCode) nodeCode := by
  have p := fst bookEnc nodeCode
  have v := snd bookEnc nodeCode
  have s := fst nodeCode rowEnc
  have r := snd nodeCode rowEnc
  have test := bool_and' (contains s r.fst')
    (beq ((length_list encNat).comp r.snd'.fst') (const 1))
  have rows := filterWith test v p.snd'.fst'.fst'
  exact flatMapWith r.snd'.fst' v rows

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.maskScore_poly
#print axioms Reservations.Paper.Fair.Search.recoverMask_poly
