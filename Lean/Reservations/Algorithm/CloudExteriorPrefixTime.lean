import CloudExteriorPrefix
import CloudExteriorEventTime

namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
abbrev bitEnc := encPair queryEnc encBool
attribute [local irreducible] encUnary encNat encRat encIntBin encPair encList encBool encBits

theorem tags_time : ComputableInPolyTime tags bitEnc encBool := by
  have i := (fst queryEnc encBool).fst'
  exact bool_not.comp (bool_or' (decide_eq' i (const 0)) (decide_eq' i (const 1)))

theorem required_time : ComputableInPolyTime required bitEnc encBool :=
  bool_and' tags_time (snd queryEnc encBool)

theorem wrong_time : ComputableInPolyTime (fun p : Pair × Bit => wrong p.1 p.2)
    (encPair pairEnc bitEnc) encBool := by
  have b := snd pairEnc bitEnc
  have eq := decide_eq' (fst pairEnc bitEnc) b.fst'.snd'
  exact bool_and' (tags_time.comp b) (bool_not.comp (decide_eq' eq b.snd'))

theorem agree_time : ComputableInPolyTime (fun p : (Pair × Pair) × Bit => agree p.1.1 p.1.2 p.2)
    (encPair (encPair pairEnc pairEnc) bitEnc) encBool := by
  have a := fst (encPair pairEnc pairEnc) bitEnc
  have b := snd (encPair pairEnc pairEnc) bitEnc
  have first := decide_eq' (decide_eq' a.fst' b.fst'.snd') b.snd'
  have second := decide_eq' (decide_eq' a.snd' b.fst'.snd') b.snd'
  exact ite_decide (decide_eq' b.fst'.fst' (const 0)) first
    (ite_decide (decide_eq' b.fst'.fst' (const 1)) second (const true))

theorem prefix_time {α : Type} {src : α ↪ List Bool}
    {n : α → ℕ} {a b : α → Pair} {s : α → List Bool}
    (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src pairEnc)
    (hb : ComputableInPolyTime b src pairEnc)
    (hs : ComputableInPolyTime s src encBits) :
    Event.Runs src (fun x => prefixEvent (n x) (a x) (b x) (s x)) := by
  have parts := (zip queryEnc encBool).comp
    ((queries_time.comp hn).prod ((bits_encList_polyTime encBool).1.comp (bitsReverse.comp hs)))
  have input := fst src pairEnc
  have tag := snd src pairEnc
  have cost := (length_list bitEnc).comp (filterWith wrong_time tag (parts.comp input))
  have need := (length_list bitEnc).comp ((ComputableInPolyTime.filter required_time).comp parts)
  have row := fst src bitEnc
  have yes := allWithInput (test := fun x => agree (a x) (b x)) parts
    (agree_time.comp (((ha.prod hb).comp row).prod (snd src bitEnc)))
  exact ⟨cost,unary_mul' need (unary_sub' hn (const 2)),yes⟩

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.prefix_time
