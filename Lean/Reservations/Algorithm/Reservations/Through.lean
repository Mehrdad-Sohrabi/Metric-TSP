import Reservations.Children
import Reservations.RowProperties

/-!
# Projection through one chord index

Later unit coordinates disappear, so lower marks owned above the chosen
index are represented by their owners' ordinary tree rows. The restricted
family has a common cographic representation.
-/
noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap Parity
open scoped Classical
set_option maxHeartbeats 1000000

variable {V I J : Type} [Fintype J] {B : Basis V I J}
    {s : Option I → V → F} {idx : J → ℕ} (o : Order B s idx)

def prefixMap (idx : J → ℕ) (k : ℕ) : (J → F) →ₗ[F] (J → F) where
  toFun a j := if idx j ≤ k then a j else 0
  map_add' a b := by funext j; by_cases h : idx j ≤ k <;> simp [h]
  map_smul' a x := by funext j; by_cases h : idx j ≤ k <;> simp [h]

omit [Fintype J] in
theorem prefix_at (k : ℕ) (x : J → F) (j : J) :
    prefixMap idx k x j = if idx j ≤ k then x j else 0 := rfl

omit [Fintype J] in
theorem unit_late (k : ℕ) (j : J) (gt : k < idx j) :
    prefixMap idx k (raw s B.chord (.inr j)) = 0 := by
  funext l
  by_cases h : l = j
  · subst l
    simp [prefix_at,gt.not_ge]
  · simp [prefix_at,raw,h]

theorem prefix_generated (B : Basis V I J) (s : Option I → V → F) (idx : J → ℕ) (k : ℕ) :
    Generated (raw s B.chord) (prefixMap idx k) := by
  intro x hx
  let U : Submodule F (J → F) :=
    Submodule.span F {a | ∃ i,raw s B.chord i = a ∧ prefixMap idx k (raw s B.chord i) = 0}
  have eq : (∑ i, x i • raw s B.chord (.inr i)) = x := by
    funext i
    simp [Finset.sum_apply,raw,mul_ite]
  rw [← eq]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : idx i ≤ k
  · have hz := congrFun (LinearMap.mem_ker.mp hx) i
    simp only [prefix_at,hi,ite_true,Pi.zero_apply] at hz
    rw [hz,zero_smul]
    exact U.zero_mem
  · exact U.smul_mem _ (Submodule.subset_span ⟨.inr i,rfl,unit_late k i (lt_of_not_ge hi)⟩)

namespace Order

def Admitted (k : ℕ) (x : J → F) : Prop :=
  Occurs o.system.raw x ∨ ∃ j, k < o.system.ht j ∧ o.system.mark j = x

theorem prefix_below (k : ℕ) {x : J → F} (h : o.system.Below (k+1) x) :
    prefixMap idx k x = x := by
  funext j
  rw [prefix_at]
  split
  · rfl
  next no =>
    have hh : testAt idx (idx j) x = 0 := h _ (lt_of_not_ge no)
    rw [at_index o.inj] at hh
    exact hh.symm

theorem prefix_of_mark (k : ℕ) (j : Owners B s) (gt : k < o.system.ht j)
    (low : o.system.Below (k+1) (o.system.mark j)) :
    prefixMap idx k (o.system.raw (o.system.p j)) = o.system.mark j := by
  have h := o.prefix_below k low
  have hz : prefixMap idx k (o.system.raw (o.system.v j)) = 0 :=
    unit_late (B := B) (s := s) k _ gt
  change prefixMap idx k (o.system.raw (o.system.p j) + o.system.raw (o.system.v j)) = _ at h
  rwa [map_add,hz,add_zero] at h

variable [Fintype I]

def visible (k : ℕ) := remain o.system.raw (prefixMap idx k)

def reduced (k : ℕ) (i : ↥(o.visible k)) := prefixMap idx k (o.system.raw i.val)

theorem includes (k : ℕ) {x : J → F} (h : o.Admitted k x)
    (low : o.system.Below (k+1) x) (ne : x ≠ 0) : Occurs (o.reduced k) x := by
  obtain ⟨i,hi⟩ : ∃ i, prefixMap idx k (o.system.raw i) = x := by
    rcases h with ⟨i,rfl⟩|⟨j,gt,rfl⟩
    · exact ⟨i,o.prefix_below k low⟩
    · exact ⟨_,o.prefix_of_mark k j gt low⟩
  have hm : i ∈ o.visible k := by simp [visible,remain,hi,ne]
  exact ⟨⟨i,hm⟩,hi⟩

theorem projected {a : Option I ⊕ J → V × V}
    (h : Represents a o.system.raw univ) (k : ℕ) :
    Represents (fun i : ↥(o.visible k) => a i.val) (o.reduced k) univ :=
  (h.project (prefixMap idx k) (prefix_generated _ _ _ _)).subtype

end Order
end Reservations.Cover.CycleTree
#print axioms Reservations.Cover.CycleTree.Order.projected
