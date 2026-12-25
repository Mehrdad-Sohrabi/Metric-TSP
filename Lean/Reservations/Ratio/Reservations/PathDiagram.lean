import Reservations.PathPhysical

/-!
# The hard and soft conflict graph from directed neighbor sets
A path order, orientation and interior confinement suffice to derive
noncrossing, the hard and soft conflict relations, and designation.
This first graph has zero scores. Its vertices and soft edges are
the indices for the eventual costs.
-/
noncomputable section
namespace Reservations.Paths.Polygon
open Finset Classical Problem
set_option maxHeartbeats 1500000

structure Diagram where
  vertices : Finset ℕ
  next : ℕ → ℕ
  targets : ℕ → Finset ℕ
  adjacent : ∀ i ∈ vertices, next i ∈ targets i
  points : ∀ i ∈ vertices, ∀ j ∈ targets i,
    (i+1 = next i ∧ next i ≤ j) ∨ (next i+1 = i ∧ j ≤ next i)
  reciprocal : ∀ i ∈ vertices, ∀ j ∈ vertices, 2 ≤ length i j → j ∈ targets i → i ∈ targets j
  inside : ∀ i ∈ vertices, ∀ x ∈ targets i, ∀ j ∈ vertices,
    min i x < j → j < max i x → ∀ y ∈ targets j, segment i x y

namespace Diagram
variable (D : Diagram)

def edge (i j : ℕ) := length i j = 1 ∨ 2 ≤ length i j ∧ j ∈ D.targets i ∧ i ∈ D.targets j

theorem outer : Outer D.vertices D.edge := by
  refine ⟨?_,?_,?_⟩
  · intro x
    simp [edge,length]
  · intro i j h
    rw [edge,length,min_comm,max_comm]
    exact h.imp id (fun h => ⟨h.1,h.2.symm⟩)
  intro a ha b hb c _ d _ hab hbc hcd hac hbd
  have hc : c ∈ D.targets a := (hac.resolve_left (by unfold length; omega)).2.1
  have hd : d ∈ D.targets b := (hbd.resolve_left (by unfold length; omega)).2.1
  have ht := D.inside a ha _ hc _ hb (by omega) (by omega) _ hd
  unfold segment at ht
  omega

def skeleton : Problem where
  vertices := D.vertices
  edge := D.edge
  outer := D.outer
  hard := fun i j => i ∈ D.vertices ∧ j ∈ D.vertices ∧ length i j = 1
  sub := fun _ _ h => .inl h.2.2
  symmetric := fun _ _ h => ⟨h.2.1,h.1,by unfold length at *; omega⟩
  weight := fun _ => 0
  penalty := fun _ _ => 0
  weight_nn := fun _ _ => le_rfl
  penalty_nn := fun _ _ _ _ => le_rfl

def layout : Layout D.skeleton where
  next := D.next
  targets := D.targets
  adjacent := D.adjacent
  points := D.points
  hard := fun _ hi _ hj => ⟨fun h => h.2.2,fun h => ⟨hi,hj,h⟩⟩
  soft := by
    intro i hi j hj hl
    change D.edge i j ↔ _
    exact ⟨fun h => (h.resolve_left (by omega)).2.1,
      fun h => .inr ⟨hl,h,D.reciprocal _ hi _ hj hl h⟩⟩
  avoids := by
    intro i hi j hj x hx y hy h₁ h₂ h₃ h₄
    have h := D.inside i hi x hx j hj (by omega) (by omega) y hy
    unfold segment at h
    omega
  inside := D.inside

end Diagram
end Reservations.Paths.Polygon
