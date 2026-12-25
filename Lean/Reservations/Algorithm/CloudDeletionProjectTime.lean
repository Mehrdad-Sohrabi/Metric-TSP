import CloudDeletionProject
import CloudThirdCodeUpperTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial running time of projection, including the bounded output
length of a pivot subtraction, on all encoded inputs. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

abbrev projectEnc := encPair runEnc encNat
abbrev projectStepEnc := encPair (encPair projectEnc nodeCode) encNat

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair leading
  slotWord firstCode settled markWord xorBits shiftSlot
variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {o : α → Owner}
    {a d : α → Bits} {k : α → ℕ}

theorem pivotOwner_time (hp : ComputableInPolyTime p src bookEnc)
    (hk : ComputableInPolyTime k src encNat) :
    ComputableInPolyTime (fun x => pivotOwner (p x) (k x)) src (encPair encBool ownEnc) := by
  have h := leading_poly.comp ((fst encNat ownEnc).prod (snd encNat ownEnc).snd'.fst'.snd'.fst')
  exact firstCode_time (filterWith h hk hp.snd'.fst'.snd')

attribute [local irreducible] pivotOwner

theorem projectStep_poly :
    ComputableInPolyTime (fun x : (((Book × Bits) × ℕ) × Bits) × ℕ =>
      projectStep x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) projectStepEnc nodeCode := by
  have x := id' (encIn:=projectStepEnc)
  have p := x.fst'.fst'.fst'.fst'
  have o := pivotOwner_time p x.snd'
  have lt := binary_lt' x.fst'.fst'.snd' x.snd'
  have b := contains x.fst'.fst'.fst'.snd' o.snd'.fst'.fst'
  have test := bool_and' (bool_and' lt (contains x.fst'.snd' x.snd')) o.fst'
  have lift := shiftSlot_time p.fst'.fst' x.fst'.snd' o.snd' b
  exact ComputableInPolyTime.ite test lift x.fst'.snd'

theorem projectWord_time (hp : ComputableInPolyTime p src bookEnc)
    (hd : ComputableInPolyTime d src nodeCode) (hk : ComputableInPolyTime k src encNat)
    (ha : ComputableInPolyTime a src nodeCode) :
    ComputableInPolyTime (fun x => projectWord (p x) (d x) (k x) (a x)) src nodeCode := by
  have xs := binary_range.comp hp.fst'.fst'
  refine foldlWith_of_bounded_growth
    (step:=fun c : (Book × Bits) × ℕ => projectStep c.1.1 c.1.2 c.2)
    ((hp.prod hd).prod hk) ((listReverse encNat).comp xs) ha projectStep_poly
    xs.polyBounded_length ?_
  intro x state t _
  simp only [projectStep]
  split
  · apply le_trans _ (Nat.le_add_left _ _)
    unfold shiftSlot xorBits
    exact length_encList_sublist encNat List.filter_sublist
  exact Nat.le_add_right _ _

attribute [local irreducible] projectStep projectWord

theorem projected_time (hp : ComputableInPolyTime p src bookEnc)
    (hd : ComputableInPolyTime d src nodeCode)
    (ho : ComputableInPolyTime o src ownEnc) :
    ComputableInPolyTime (fun x => projected (p x) (d x) (o x)) src nodesCode := by
  have y := fst projectEnc rowEnc
  have a' := (snd projectEnc rowEnc).snd'.fst'
  have f := projectWord_time y.fst'.fst' y.fst'.snd' y.snd' a'
  have g := mapWith f id' (id' (encIn:=projectEnc)).fst'.fst'.snd'.fst'.fst'
  have test := leading_poly.comp ((snd nodeCode encNat).prod (fst nodeCode encNat))
  have layer := filterWith test ho.snd'.fst'.snd'.fst' (binary_range.comp hp.fst'.fst')
  exact flatMapWith g (hp.prod hd) layer

theorem presentCode_time (hp : ComputableInPolyTime p src bookEnc)
    (hd : ComputableInPolyTime d src nodeCode) (ho : ComputableInPolyTime o src ownEnc)
    (ha : ComputableInPolyTime a src nodeCode) :
    ComputableInPolyTime (fun x => presentCode (p x) (d x) (o x) (a x)) src encBool :=
  contains (projected_time hp hd ho) ha
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.presentCode_time
