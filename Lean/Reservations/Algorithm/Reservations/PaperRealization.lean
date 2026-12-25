import Reservations.PaperDeletionRule

/-!
# Simultaneous row realization on the actual ordered system, §13

A projected occurrence is retained for each needed value. Upper
substitutions preserve all lower rows and all lower coordinates.
The ordered physical system has the required generators because
its chord columns are the coordinate units.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open Cover.CycleTree (Represents Occurs remain)
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A V : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def EarlierGenerators : Prop :=
  ∀ k, D.mark k ∈ Submodule.span F {x | x ≠ 0 ∧ Occurs D.raw x ∧ D.Below (D.ht k) x}

variable [Fintype I]

def projectedSet (d : J → Bool) (k : ℕ) :=
  univ.image (fun i => D.project d k (D.raw i)) \ {0}

theorem projected_mem {d : J → Bool} {k : ℕ} {a : A} :
    a ∈ D.projectedSet d k ↔ a ≠ 0 ∧ D.PresentAt d k a := by
  simp only [projectedSet,mem_sdiff,mem_image,mem_univ,true_and,mem_singleton,PresentAt,and_comm]

theorem realize {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) (gen : D.EarlierGenerators) {H : Set A} (j : J) (b : Bool)
    (d : J → Bool)
    (current : ∀ a ∈ D.opposite H j b, D.PresentAt d (D.ht j) (D.value j (!b) + a)) :
    ∃ W : Type, Nonempty (D.Layer H j b W) := by
  have : Nonempty I := ⟨D.slot j b⟩
  have hp := hg.project (D.project d (D.ht j)) (D.project_generated d (D.ht j))
  have occ (a) (ha : a ∈ D.projectedSet d (D.ht j)) :
      ∃ e ∈ remain D.raw (D.project d (D.ht j)), (D.project d (D.ht j) ∘ D.raw) e = a := by
    obtain ⟨nz,i,h⟩ := D.projected_mem.mp ha
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun z => nz (h.symm.trans z)⟩,h⟩
  obtain ⟨W,R,eq⟩ := display_of_rows hp _ occ
  refine ⟨W,⟨⟨R,?_,?_,?_,?_⟩⟩⟩
  · intro k hk e
    rw [eq,D.projected_mem]
    exact ⟨D.slot_neP _ _,D.slot_present d hk e⟩
  · intro a ha
    rw [eq,D.projected_mem]
    refine ⟨?_,current a ha⟩
    obtain ⟨k,e,lt,rfl⟩ := ha.1
    intro bad
    have t := (D.repr_top (!b) e lt (rfl : D.value j (!b) + D.value k e = _)).2
    rw [bad,map_zero] at t
    exact zero_ne_one t
  · intro k gt low
    rw [eq,D.projected_mem]
    exact ⟨hh.nz k,D.mark_present d gt (fun r hr => low _ (by omega))⟩
  intro k le
  refine Submodule.span_mono ?_ (gen k)
  rintro x ⟨nz,⟨i,rfl⟩,off⟩
  refine ⟨?_,off⟩
  rw [eq,D.projected_mem]
  exact ⟨nz,i,D.project_fix d (fun r hr => off _ (by omega))⟩

end Reservations.Selection.System

namespace Reservations.Cover.CycleTree.Order
open Finset Selection
open scoped Classical
set_option maxHeartbeats 1500000
variable {I J V : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
  {idx : J → ℕ} (o : Order B s idx)

theorem earlier_generators : o.system.EarlierGenerators := by
  intro k
  let u := o.system.mark k
  let e : J → J → F := fun i t => if t=i then 1 else 0
  have sum : ∑ i, u i • e i = u := by
    funext i
    simp [e,Finset.sum_apply,mul_ite]
  change u ∈ _
  rw [←sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : u i = 0
  · rw [hi,zero_smul]
    exact Submodule.zero_mem _
  have prior : idx i < o.system.ht k := by
    by_contra! le
    have hz := o.system.mark_lower k _ le
    change testAt idx (idx i) u = 0 at hz
    rw [at_index o.inj] at hz
    exact hi hz
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_,?_,?_⟩)
  · intro h
    have z := congrFun h i
    simp [e] at z
  · refine ⟨Sum.inr i,?_⟩
    funext t
    simp [Order.system,raw,e,eq_comm]
  intro n hn
  change testAt idx n (e i) = 0
  by_cases h : ∃ t, idx t = n
  · obtain ⟨t,rfl⟩ := h
    have ne : t ≠ i := by rintro rfl; omega
    rw [at_index o.inj]
    exact ite_eq_right ne
  simp [testAt,h]

end Reservations.Cover.CycleTree.Order
