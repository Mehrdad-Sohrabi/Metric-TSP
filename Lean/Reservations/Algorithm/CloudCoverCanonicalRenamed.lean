import CloudCoverCanonicalLabels
import CloudCoverCanonicalIndex
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A simultaneous reindexing of tree edges, partners and cuts.
The chord arrays of all group sums change by the same invertible
coordinate relabeling. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8800

variable {n : ℕ} {I K E : Type} {G : Groups n I K}
    {A : Physical G E} {f : Physical.Sides (n := n) (I := I)}

abbrev Aux (K : Type) := {e : Option K // e ≠ none}

def renameCut (π : Equiv.Perm I) (f : Physical.Sides (I:=I) (n:=n)) :
    Physical.Sides (I:=I) (n:=n) := fun i => f (i.map π)

def renameChord (π : Equiv.Perm I) : Equiv.Perm (I ⊕ Aux K) :=
  Equiv.sumCongr π (Equiv.refl _)

variable {a : Fin n}

theorem cut_renamed (π : Equiv.Perm I) (cut : (standard G a).Elementary f) :
    (standard (relabel G π) a).Elementary (renameCut π f) := by
  intro i j
  have h : (standard (relabel G π) a).basis.tree j =
      (standard G a).basis.tree (j.map π) := by cases j <;> rfl
  rw [h,renameCut,cut]
  cases i <;> cases j <;> simp [π.injective.eq_iff]

def markRow (G : Groups n I K) (a : Fin n) (f : Physical.Sides (I:=I) (n:=n)) (i : I) :
    (I ⊕ Aux K) → F := groupSum (standard G a).basis f i

theorem mark_renamed (π : Equiv.Perm I) (j : I) :
    markRow (relabel G π) a (renameCut π f) j =
      markRow G a f (π j) ∘ renameChord π := by
  funext z
  have rhs (H : Groups n I K) (g : Physical.Sides (n:=n) (I:=I)) (i : I) (w : I ⊕ Aux K) :
      markRow H a g i w =
      diff (g (some i)) ((standard H a).basis.chord w) - if w = .inl i then 1 else 0 := by
    unfold markRow
    refine (congrFun (sum_eq (standard H a) g i) w).trans ?_
    by_cases h : w = Sum.inl i
    · subst w; simp [Physical.rows,edgeRows,Physical.basis]; exact ite_eq_left rfl
    simp [Physical.rows,edgeRows,Physical.basis,h]
    exact ite_eq_right h
  rw [Function.comp_apply,rhs,rhs]
  have eqf : renameCut π f (some j) = f (some (π j)) := rfl
  rw [eqf]
  have ch : (standard (relabel G π) a).basis.chord z =
      (standard G a).basis.chord (renameChord π z) := by cases z <;> rfl
  rw [ch]
  have eq : (renameChord (K:=K) π z = Sum.inl (π j)) ↔ z = Sum.inl j :=
    ⟨fun h => (renameChord (K:=K) π).injective (show renameChord π z = renameChord (K:=K) π (.inl j) from h),fun e => by rw [e];rfl⟩
  simp only [eq]

theorem choose_eq {Q R : I → Prop} (h : ∃ i, Q i) (k : ∃ i, R i)
    (h₀ : ∀ i, Q i ↔ R i) : h.choose = k.choose := by
  have eq : Q = R := funext fun i => propext (h₀ i)
  subst R
  rfl

variable [Fintype I]

def arrange (G : Groups n I K) (a : Fin n) (f : Physical.Sides (I:=I) (n:=n))
    (d : I → ℕ) := perm (markRow G a f) d

theorem lowest (G : Groups n I K) (a : Fin n) (f : Physical.Sides (I:=I) (n:=n))
    (d : I → ℕ) :
    let π := arrange G a f d
    let B := (standard (relabel G π) a).basis
    let g := renameCut π f
    ∀ j : Owners B g, ∀ i, groupSum B g i = j.val →
      d (π (owner B g j)) ≤ d (π i) := by
  intro π B g j i hi
  have same (k : I) : groupSum B g k = markRow G a f k ∘ renameChord π :=
    (mark_renamed π k).trans
      (congrArg (· ∘ renameChord π) (perm_mem (markRow G a f) d k))
  have eq : owner B g j = first (markRow G a f) i := by
    apply choose_eq j.property.1 (belongs (markRow G a f) i)
    intro k
    rw [← hi,same,same]
    exact ⟨fun x => funext fun z => by
      obtain ⟨t,rfl⟩ := (renameChord (K:=K) π).surjective z
      exact congrFun x t,fun e => congrArg (· ∘ renameChord π) e⟩
  rw [eq]
  exact perm_le (markRow G a f) d i

end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.lowest
