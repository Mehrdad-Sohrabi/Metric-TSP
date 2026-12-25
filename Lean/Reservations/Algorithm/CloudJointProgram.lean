import CloudJointMachine
import CloudKeepEdges
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing cable omissions from individual cable requests

The three fields of a ticket are its rank in the order of activation,
the two orientations of its cable, and the prerequisite edges. The
band supplies its initial tree, the forest to preserve, and all active
tickets. Rows may repeat and be presented in arbitrary order. -/
namespace Reservations.Paper.Cable
open Flex

abbrev Ticket := ℕ × Rows × Rows
abbrev Tickets := List Ticket
abbrev Band := Tree × Rows × Tickets

def cables (C : Tickets) := C.flatMap fun t => t.2.1

def before (C : Tickets) (t : Ticket) : Rows :=
  t.2.2 ++ cables (C.filter fun r => decide (r.1 < t.1))

def stagesAt (C : Tickets) (t : Ticket) : Stages :=
  [before C t, t.2.1 ++ before C t]

def stages (D : Band) : Stages := D.2.1 :: D.2.2.flatMap (stagesAt D.2.2)

def canonical (n : ℕ) (R : Rows) : Rows := (indices n).filter (R.contains ·)

def addRow (S : Stages) (r : Rows) : Stages :=
  if S.contains r then S else r :: S

def distinct (S : Stages) := S.foldl addRow []

def graphJob (D : Band) : Job :=
  ((D.1.1,D.1.2 ++ cables D.2.2),
   distinct ((stages D).map (canonical D.1.1.length)))

def removed (selected anchors : Rows) (e : Index) : Bool :=
  !(selected.contains e) || anchors.contains e

def omissions (D : Band) : Rows :=
  D.1.2.filter (removed (select (graphJob D)) (cables D.2.2))

theorem distinct_aux (S : Stages) (L : Stages) (h : L.Nodup) :
    (S.foldl addRow L).Nodup ∧
      ∀ r, r ∈ S.foldl addRow L ↔ r ∈ L ∨ r ∈ S := by
  induction S generalizing L with
  | nil => exact ⟨h,fun r => by simp⟩
  | cons s S ih =>
    have nodup : (addRow L s).Nodup := by
      by_cases p : s ∈ L <;> simp [addRow,p,h]
    obtain ⟨un,mem⟩ := ih _ nodup
    refine ⟨un,fun r => ?_⟩
    rw [List.foldl_cons,mem]
    by_cases p : s ∈ L <;> simp [addRow,p] <;> grind

theorem distinct_nodup (S : Stages) : (distinct S).Nodup := (distinct_aux S [] (by simp)).1

theorem mem_distinct {r : Rows} {S : Stages} : r ∈ distinct S ↔ r ∈ S := by
  simpa [distinct] using (distinct_aux S [] (by simp)).2 r

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.mem_distinct
