import CloudExteriorScript
import CloudExteriorIssueTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut Paper.Cable
set_option maxHeartbeats 1450000
set_option maxRecDepth 9300
attribute [local irreducible] encRat encUnary encList encPair encBool encNat encBits outward

abbrev actionEnc := encPair nodeCode (encPair nodeCode
  (encPair pairEnc (encPair encBool (encPair bookEnc bookEnc))))
abbrev scriptEnc := encList actionEnc

theorem finite_time {α β : Type} [Fintype α] {src : α ↪ List Bool} {dst : β ↪ List Bool}
    (f : α → β) (fallback : β) : ComputableInPolyTime f src dst := by
  classical
  have partials (D : Finset α) :
      ∃ g : α → β, ComputableInPolyTime g src dst ∧ ∀ i ∈ D, g i = f i := by
    induction D using Finset.induction_on with
    | empty => exact ⟨_,const fallback,by simp⟩
    | @insert a D _ ih =>
      obtain ⟨g,hg,eq⟩ := ih
      refine ⟨_,ite_decide (decide_eq' (id' (encIn:=src)) (const a)) (const (f a)) hg,?_⟩
      intro i hi
      change (if i = a then f a else g i) = f i
      by_cases same : i = a
      · simp [same]
      rw [ite_eq_right same]
      exact eq i ((Finset.mem_insert.mp hi).resolve_left same)
  obtain ⟨g,hg,eq⟩ := partials Finset.univ
  exact (show g = f from funext (fun i => eq i (Finset.mem_univ _))) ▸ hg

theorem allowable_time :
    ComputableInPolyTime (fun p : ActionRow × Pair => allowable p.1 p.2)
      (encPair actionEnc pairEnc) encBool := by
  have b := fst actionEnc pairEnc
  have e := snd actionEnc pairEnc
  have u := b.snd'.fst'
  exact bool_and' (outward_time u u e) (bool_not.comp (outward_time b.fst' u e))

attribute [local irreducible] allowable
theorem submitOne_time :
    ComputableInPolyTime (fun p : ℕ × ActionRow => submitOne p.1 p.2)
      (encPair encUnary actionEnc) sourceCode := by
  have m := fst encUnary actionEnc
  have b := snd encUnary actionEnc
  have cut := filterWith allowable_time b (pairs_poly.comp m)
  exact (bin_time.comp b.snd'.snd'.fst').prod (b.snd'.fst'.prod (binList_time.comp cut))

attribute [local irreducible] submitOne
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {book : α → List Pair}
  {S : α → List ActionRow}

theorem submitAll_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime S src scriptEnc) :
    ComputableInPolyTime (fun w => submitAll (n w) (S w)) src (encList sourceCode) := by
  have b := id' (encIn:=actionEnc)
  exact mapWith submitOne_time hn
    ((ComputableInPolyTime.filter b.snd'.snd'.snd'.fst').comp hs)

theorem revised_time (hb : ComputableInPolyTime book src bookEnc)
    (hs : ComputableInPolyTime S src scriptEnc) :
    ComputableInPolyTime (fun w => revised (book w) (S w)) src bookEnc := by
  have f := (id' (encIn:=actionEnc)).snd'.snd'.snd'.snd'
  have d := (flatten pairEnc).comp ((ComputableInPolyTime.map f.fst').comp hs)
  have a := (flatten pairEnc).comp ((ComputableInPolyTime.map f.snd').comp hs)
  have test := bool_not.comp (contains (fst bookEnc pairEnc) (snd bookEnc pairEnc))
  exact (listAppend pairEnc).comp ((filterWith test d hb).prod a)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.finite_time
#print axioms Reservations.Exterior.Code.submitAll_time
#print axioms Reservations.Exterior.Code.revised_time
