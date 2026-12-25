import CloudJointColorsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A bounded traversal for each candidate site -/
namespace Reservations.Paper.Cable.Coloring
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1600000
set_option maxRecDepth 8200

theorem smaller (i : Row) (l : List Row) (b : Bool) (u v : Key) (t : Row) :
    (stateCode (advance t i l b u v)).length ≤ (stateCode (i::l,b,u,v)).length := by
  have h : (rowsCode (branch i (here i t) l)).length ≤ (rowsCode l).length :=
    length_encList_sublist rowCode List.filter_sublist
  have eq (b : Bool) : (encBool b).length = (encBool false).length := by cases b <;> rfl
  simp only [stateCode,pairCode,advance,length_encPair,eq]
  have r : (rowsCode (i::l)).length = 2 * (rowCode i).length + 1 + (rowsCode l).length := by
    simp only [rowsCode,encList_cons,List.length_append,length_frame]
  rw [r]
  simp only [rowCode,length_encPair]
  split
  · have q : stay i u v = v ∨ stay i u v = z i := by
      unfold stay
      split_ifs <;> simp
    rcases q with q|q <;> simp only [length_encPair,q,z] <;> omega
  have q : other i (side i u v) = x i ∨ other i (side i u v) = y i := by
    unfold other
    split <;> simp
  rcases q with q|q <;> simp only [length_encPair,q,x,y,z] <;> omega

theorem shorter (t : Row) (s : State) :
    (stateCode (step t s)).length ≤ (stateCode s).length := by
  obtain ⟨l,b,u,v⟩ := s
  cases l with
  | nil => simp [step]
  | cons i l =>
    by_cases e : t.1 = i.1
    · simp [step,e]
    simpa [step,e] using smaller i l b u v t

section
attribute [local irreducible] encPair encList encNat encUnary step

theorem color_poly : ComputableInPolyTime (fun p : List Row × Row => color p.1 p.2)
    taskCode encBool := by
  have l := fst rowsCode rowCode
  have count := (length_list rowCode).comp l
  have init : ComputableInPolyTime (fun p : List Row × Row => start p.1)
      taskCode stateCode := l.prod (const (true,(0,0),(0,1)))
  have single := step_poly.comp ((fst taskCode stateCode).snd'.prod (snd taskCode stateCode))
  have h := iterateWithInput_of_bounded_growth
    (step:=fun p : List Row × Row => step p.2)
    count init single (growth:=fun p => (rowsCode p.1).length)
    ⟨l.polyBounded_length,fun p s => (shorter p.2 s).trans (Nat.le_add_right _ _)⟩
  exact h.snd'.fst'

attribute [local irreducible] color
theorem chosen_poly (b : Bool) :
    ComputableInPolyTime (chosen b) rowsCode nodeCode := by
  have all := id' (encIn:=rowsCode)
  have yes := color_poly.beq (const b)
  exact (ComputableInPolyTime.map (fst encNat (encPair indexCode
    (encPair indexCode (encPair indexCode linksCode))))).comp (filterWith yes all all)

end
end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.chosen_poly
