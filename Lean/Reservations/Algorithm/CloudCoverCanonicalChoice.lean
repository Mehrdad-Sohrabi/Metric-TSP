import CloudCoverCanonicalDisplay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A change of labels suffices to force canonical representatives.
Within each class of equal rows, interchange the classically chosen
index and the least printed index. The predicate defining the class
is unchanged, so the classical choice on indices is unchanged too. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8800

variable {n : ℕ} {I K E : Type} {G : Groups n I K}
    {A : Physical G E} {f : Physical.Sides (n := n) (I := I)}

variable {V : Type}

def classes [Fintype I] (r : I → V) (i : I) := univ.filter fun j => r j = r i

theorem belongs (r : I → V) (i : I) : ∃ j, r j = r i := ⟨i,rfl⟩

def first (r : I → V) (i : I) := (belongs r i).choose

theorem same_first {r : I → V} {i j : I} (he : r i = r j) : first r i = first r j := by
  unfold first
  congr 1
  exact funext (fun x => congrArg (r x = ·) he)

variable [Fintype I]

theorem least (r : I → V) (d : I → ℕ) (i : I) :
    ∃ j, r j = r i ∧ ∀ k, r k = r i → d j ≤ d k := by
  have ne : (classes r i).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨j,hj,hl⟩ := exists_min_image _ d ne
  exact ⟨j,(mem_filter.mp hj).2,fun k e => hl k (mem_filter.mpr ⟨mem_univ _,e⟩)⟩

def leader (r : I → V) (d : I → ℕ) (i : I) := (least r d i).choose

theorem same_leader {r : I → V} {d : I → ℕ} {i j : I} (he : r i = r j) :
    leader r d i = leader r d j := by
  unfold leader
  congr 1
  funext k
  rw [he]

def switch (r : I → V) (d : I → ℕ) (i : I) :=
  Equiv.swap (first r i) (leader r d i)

theorem same_switch {r : I → V} {d : I → ℕ} {i j : I} (he : r i = r j) :
    switch r d i = switch r d j := by
  rw [switch,switch,same_first he,same_leader he]

theorem switch_mem (r : I → V) (d : I → ℕ) (i : I) : r (switch r d i i) = r i := by
  have a : r (first r i) = r i := (belongs r i).choose_spec
  have b : r (leader r d i) = r i := (least r d i).choose_spec.1
  by_cases h : i = first r i
  · rw [switch, Equiv.swap_apply_def,ite_eq_left h]
    exact b
  by_cases k : i = leader r d i
  · rw [switch,Equiv.swap_apply_def,ite_eq_right h,ite_eq_left k]
    exact a
  rw [switch,Equiv.swap_apply_of_ne_of_ne h k]

def perm (r : I → V) (d : I → ℕ) : Equiv.Perm I :=
  let g := fun i => switch r d i i
  have inv : Function.Involutive g := by
    intro i
    dsimp only [g]
    rw [same_switch (switch_mem r d i),switch,Equiv.swap_apply_self]
  ⟨g,g,inv,inv⟩

theorem perm_mem (r : I → V) (d : I → ℕ) (i : I) : r (perm r d i) = r i :=
  switch_mem r d i

theorem perm_le (r : I → V) (d : I → ℕ) (i : I) :
    d (perm r d (first r i)) ≤ d (perm r d i) := by
  change d (switch r d (first r i) (first r i)) ≤ _
  have eq : r (first r i) = r i := (belongs r i).choose_spec
  rw [same_switch eq,switch,Equiv.swap_apply_left]
  exact (least r d i).choose_spec.2 _ (perm_mem r d i)

end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.perm_le
