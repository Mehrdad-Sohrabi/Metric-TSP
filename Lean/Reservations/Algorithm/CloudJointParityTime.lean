import CloudJointParity
import CloudJointMachineTime
import CloudJointHistoryTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for ordinary parity replay

Each iteration inserts exactly one of the two listed labels.
The length of its encoding is bounded by that of the source row.
This argument applies to every input, regardless of the geometry. -/
namespace Reservations.Paper.Cable
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2400000
set_option maxRecDepth 8800

abbrev pairRowCode := encPair nodeCode (encPair indexCode indexCode)
abbrev pairRowsCode := encList pairRowCode
abbrev ordinaryCode := encPair linksCode pairRowsCode
abbrev cutCode := encPair nodeCode linksCode
abbrev chosenCode := encPair linksCode linksCode
abbrev retainCode := encPair chosenCode pairRowCode
abbrev questionCode := encPair linksCode sidesCode
abbrev probeCode := encPair ordinaryCode questionCode

section
attribute [local irreducible] encUnary encNat encList encPair

theorem hit_poly :
    ComputableInPolyTime (fun p : City × Index => hit p.1 p.2)
      (encPair nodeCode indexCode) encBool := by
  have x := fst nodeCode indexCode
  have p := snd nodeCode indexCode
  have left := contains x p.fst'
  have right := contains x p.snd'
  exact bool_or' (bool_and' left (bool_not.comp right)) (bool_and' right (bool_not.comp left))

theorem odd_poly :
    ComputableInPolyTime (fun p : City × Rows => odd p.1 p.2) cutCode encBool := by
  have c := filterWith hit_poly (fst nodeCode linksCode) (snd nodeCode linksCode)
  have count := (length_list indexCode).comp c
  have two : ComputableInPolyTime (fun _ : City × Rows => 2) cutCode encUnary := const 2
  exact bool_not.comp (decide_eq' (unary_mod' count two) (const 0))

attribute [local irreducible] hit odd

theorem retain_poly :
    ComputableInPolyTime (fun p : (Rows × Rows) × PairRow =>
      retain p.1.1 p.1.2 p.2) retainCode linksCode := by
  have step := fst chosenCode pairRowCode
  have row := snd chosenCode pairRowCode
  have all := (listAppend indexCode).comp step
  have question := odd_poly.comp (row.fst'.prod all)
  have chosen := ite' question row.snd'.snd' row.snd'.fst'
  exact (cons indexCode).comp (chosen.prod step.snd')

theorem replay_poly :
    ComputableInPolyTime replay ordinaryCode linksCode := by
  have rows := snd linksCode pairRowsCode
  refine foldlWith_of_bounded_growth (step:=retain)
    (fst linksCode pairRowsCode) rows (const []) retain_poly rows.polyBounded_length ?_
  intro p state r hr
  have le := length_encList_sublist pairRowCode (List.singleton_sublist.mpr hr)
  simp only [retain,linksCode,pairRowsCode,encList_cons,List.length_append,length_frame,
    encList_nil,List.length_nil] at le ⊢
  rw [show pairRowCode = encPair nodeCode (encPair indexCode indexCode) from rfl,
    length_encPair,length_encPair] at le
  unfold pairRowCode
  split <;> omega

attribute [local irreducible] replay

theorem check_poly : ComputableInPolyTime check probeCode bitCode := by
  have rows := replay_poly.comp (fst ordinaryCode questionCode)
  have p := snd ordinaryCode questionCode
  have all := (listAppend indexCode).comp (p.fst'.prod rows)
  exact (odd_poly.comp (p.snd'.fst'.prod all)).prod (odd_poly.comp (p.snd'.snd'.prod all))

theorem plan_poly {α : Type} {e : α ↪ List Bool}
    {count : α → ℕ} {build : α × History → Query}
    (hc : ComputableInPolyTime count e encUnary)
    (hb : ComputableInPolyTime build (encPair e historyCode) probeCode) :
    ComputableInPolyTime (compute count (check ∘ build)) e historyCode :=
  compute_poly hc (check_poly.comp hb)

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.plan_poly
