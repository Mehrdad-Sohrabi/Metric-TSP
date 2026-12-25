import CloudSecondDivision
import CloudCoverFairTrialTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The intermediate vectors are sublists of the coordinate list after a
reduction, including on malformed instances. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500

abbrev residueEnc := encPair seekEnc nodeCode

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair hit settled xorBits

theorem leading_poly : ComputableInPolyTime (fun p : ℕ × Bits => leading p.1 p.2)
    pointEnc encBool := in_layer_poly

theorem divideStep_poly :
    ComputableInPolyTime (fun p : ((ℕ × Rows) × Bits) × ℕ => divideStep p.1.1 p.1.2 p.2)
      (encPair residueEnc encNat) nodeCode := by
  have p := fst residueEnc encNat
  have k := snd residueEnc encNat
  have d := listHeadDWithInput (filterWith leading_poly k p.fst'.snd') (const [])
  exact ComputableInPolyTime.ite (contains p.snd' k)
    (xorBits_poly.comp ((p.fst'.fst'.prod p.snd').prod d)) p.snd'

theorem divides_poly : ComputableInPolyTime (fun p : (ℕ × Rows) × Bits =>
    divides p.1.1 p.1.2 p.2) residueEnc encBool := by
  have c := fst seekEnc nodeCode
  have xs := binary_range.comp c.fst'
  apply (listIsEmpty' encNat).comp
  refine foldlWith_of_bounded_growth (step:=divideStep)
    c ((listReverse encNat).comp xs) (snd seekEnc nodeCode) divideStep_poly
    xs.polyBounded_length ?_
  intro p state k _
  simp only [divideStep]
  split
  · apply le_trans _ (Nat.le_add_left _ _)
    unfold xorBits
    exact length_encList_sublist encNat List.filter_sublist
  exact Nat.le_add_right _ _

theorem lanes_poly :
    ComputableInPolyTime (fun p : Book × Bits => lanes p.1 p.2) runEnc nodesCode := by
  have yes := contains (fst nodeCode rowEnc) (snd nodeCode rowEnc).fst'
  have selected := filterWith yes (snd bookEnc nodeCode) (fst bookEnc nodeCode).snd'.fst'.fst'
  exact (ComputableInPolyTime.map (snd encNat (encPair nodeCode encRat)).fst').comp selected

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.divides_poly
#print axioms Reservations.Paper.Fair.Search.lanes_poly


