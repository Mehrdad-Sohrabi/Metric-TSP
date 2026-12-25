import CloudCoverFair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The greedy mask search is a bounded fold over the coordinates.
The mask always grows by at most a single listed coordinate. -/
namespace Reservations.Paper.Fair
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex
set_option maxHeartbeats 1650000
set_option maxRecDepth 8000
abbrev seekEnc := encPair encUnary nodesCode
abbrev scanEnc := encPair (encPair nodesCode nodeCode) encNat
abbrev probeEnc := encPair nodeCode nodeCode
abbrev pointEnc := encPair encNat nodeCode

section
attribute [local irreducible] encUnary encNat encList encPair

theorem hit_poly : ComputableInPolyTime (fun p : Bits × Bits => hit p.1 p.2) probeEnc encBool := by
  have yes := contains (fst nodeCode encNat) (snd nodeCode encNat)
  have v := filterWith yes (fst nodeCode nodeCode) (snd nodeCode nodeCode)
  have count := (length_list encNat).comp v
  exact beq (unary_mod' count (const 2)) (const 1)

theorem in_layer_poly :
    ComputableInPolyTime (fun p : ℕ × Bits => settled (p.1+1) p.2 && p.2.contains p.1)
      pointEnc encBool := by
  have k := fst encNat nodeCode
  have t := snd encNat nodeCode
  have lt := binary_lt' (snd encNat encNat) (binary_add' (fst encNat encNat) (const 1))
  exact bool_and' (allWith lt k t) (contains t k)

attribute [local irreducible] hit settled

theorem update_poly :
    ComputableInPolyTime (fun p : (Rows × Bits) × ℕ => update p.1.1 p.1.2 p.2)
      scanEnc nodeCode := by
  have k := snd (encPair nodesCode nodeCode) encNat
  have v := fst (encPair nodesCode nodeCode) encNat
  have s := filterWith in_layer_poly k v.fst'
  have count := (length_list nodeCode).comp (filterWith hit_poly v.snd' s)
  have test := unary_lt' (unary_mul' (const 2) count) ((length_list nodeCode).comp s)
  exact ite_decide test ((cons encNat).comp (k.prod v.snd')) v.snd'

theorem half_poly : ComputableInPolyTime (fun p : ℕ × Rows => half p.1 p.2) seekEnc nodeCode := by
  have xs := binary_range.comp (fst encUnary nodesCode)
  refine foldlWith_of_bounded_growth (step:=update)
    (snd encUnary nodesCode) xs (const []) update_poly xs.polyBounded_length ?_
  intro p state q hq
  have le := length_encList_sublist encNat (List.singleton_sublist.mpr hq)
  simp only [update]
  split
  · simp only [Function.comp_apply,nodeCode,encList_cons,List.length_append,length_frame,encList_nil,
      List.length_nil] at le ⊢
    omega
  exact Nat.le_add_right _ _

theorem xorBits_poly :
    ComputableInPolyTime (fun p : (ℕ × Bits) × Bits => xorBits p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary nodeCode) nodeCode) nodeCode := by
  have s := fst probeEnc encNat
  have i := snd probeEnc encNat
  have t := bool_xor.comp ((contains s.fst' i).prod (contains s.snd' i))
  have p := fst (encPair encUnary nodeCode) nodeCode
  exact filterWith t (p.snd'.prod (snd (encPair encUnary nodeCode) nodeCode))
    (binary_range.comp p.fst')

end
end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.half_poly
#print axioms Reservations.Paper.Fair.xorBits_poly
