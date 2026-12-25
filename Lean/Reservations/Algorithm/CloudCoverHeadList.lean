import CloudKeepEdges
import Reservations.ThresholdDiagram
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Semantic interpretation of a list of virtual head pairs, with
separate indexing conventions for paid and free adjacencies. -/
namespace Reservations.Paper.DirectedLP
open Laminar Flex SmallCut
variable {n m k : ℕ} {L : Family n}

def ListsHeads (heads : Fin m → Heads L) (E : Sides) : Prop :=
  ∀ U V, (∃ e ∈ E, members n e.1 = U ∧ members n e.2 = V) ↔
    ∃ i b, ((heads i).head b).val = U ∧ ((heads i).head (!b)).val = V

def ListsPaid (heads : Fin (m+k) → Heads L) (E : Sides) : Prop :=
  ∀ U V, (∃ e ∈ E, members n e.1 = U ∧ members n e.2 = V) ↔
    ∃ i : Fin m, ∃ b, ((heads (Fin.castAdd k i)).head b).val = U ∧
      ((heads (Fin.castAdd k i)).head (!b)).val = V

def ListsFree (heads : Fin (m+k) → Heads L) (E : Sides) : Prop :=
  ∀ U V, (∃ e ∈ E, members n e.1 = U ∧ members n e.2 = V) ↔
    ∃ i : Fin k, ∃ b, ((heads (Fin.natAdd m i)).head b).val = U ∧
      ((heads (Fin.natAdd m i)).head (!b)).val = V

theorem append_heads {heads : Fin (m+k) → Heads L} {A B : Sides}
    (ha : ListsPaid heads A) (hb : ListsFree heads B) : ListsHeads heads (A ++ B) := by
  intro U V
  have eq : (∃ e ∈ A ++ B, members n e.1 = U ∧ members n e.2 = V) ↔
      (∃ e ∈ A, members n e.1 = U ∧ members n e.2 = V) ∨
      (∃ e ∈ B, members n e.1 = U ∧ members n e.2 = V) := by
    simp only [List.mem_append,or_and_right,exists_or]
  rw [eq,ha,hb]
  constructor
  · rintro (⟨i,h⟩|⟨i,h⟩)
    · exact ⟨Fin.castAdd k i,h⟩
    exact ⟨Fin.natAdd m i,h⟩
  · rintro ⟨j,h⟩
    cases j using Fin.addCases with
    | left i => exact .inl ⟨i,h⟩
    | right i => exact .inr ⟨i,h⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.append_heads
