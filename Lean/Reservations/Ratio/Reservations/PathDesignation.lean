import Reservations.PathTriangle
import Reservations.PathComparison

/-!
# Orienting and designating soft conflicts on a path
A chord on the positive witnesses points inward at both ends. If both
ends also had farther alternatives the two alternatives would cross.
Each chord therefore has an endpoint at which it is a longest choice.
Choosing such endpoints assigns at most one exclusion to any witness.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open Finset Classical
set_option maxHeartbeats 1300000

/-- Positions in the given path order. The other targets need not be
witnesses. Edges of length one are the hard conflicts. -/
structure Layout (P : Problem) where
  next : ℕ → ℕ
  targets : ℕ → Finset ℕ
  adjacent : ∀ i ∈ P.vertices, next i ∈ targets i
  points : ∀ i ∈ P.vertices, ∀ j ∈ targets i,
    (i+1 = next i ∧ next i ≤ j) ∨ (next i+1 = i ∧ j ≤ next i)
  hard : ∀ i ∈ P.vertices, ∀ j ∈ P.vertices, P.hard i j ↔ length i j = 1
  soft : ∀ i ∈ P.vertices, ∀ j ∈ P.vertices, 2 ≤ length i j →
    (P.edge i j ↔ j ∈ targets i)
  avoids : ∀ i ∈ P.vertices, ∀ j ∈ P.vertices, ∀ x ∈ targets i, ∀ y ∈ targets j,
    i < j → i < x → j < x → y < i → False
  inside : ∀ i ∈ P.vertices, ∀ x ∈ targets i, ∀ j ∈ P.vertices,
    min i x < j → j < max i x → ∀ y ∈ targets j, segment i x y

variable {P : Problem} {i j k : ℕ}

namespace Layout
variable (L : Layout P)

def inward (i j : ℕ) := ∀ x ∈ L.targets i, segment i j x

theorem incident (e : P.Soft) :
    e.val.1 ∈ P.vertices ∧ e.val.2 ∈ P.vertices ∧ e.val.1 < e.val.2 ∧
    e.val.1+1 < e.val.2 ∧ e.val.2 ∈ L.targets e.val.1 ∧ e.val.1 ∈ L.targets e.val.2 := by
  obtain ⟨hm,hl,he,hn⟩ := mem_filter.mp e.property
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  have h : length e.val.1 e.val.2 ≠ 1 := fun h => hn ((L.hard _ ha _ hb).mpr h)
  have h' : e.val.1+1 < e.val.2 := by unfold length at h; omega
  exact ⟨ha,hb,hl,h',(L.soft _ ha _ hb (by unfold length; omega)).mp he,
    (L.soft _ hb _ ha (by unfold length; omega)).mp (P.outer.2.1 _ _ he)⟩

theorem soft_edge (hi : i ∈ P.vertices) (hj : j ∈ P.vertices) (h : j ∈ L.targets i)
    (hl : 2 ≤ length i j) : ordered i j ∈ P.soft := by
  have he := (L.soft i hi j hj hl).mpr h
  have hn : ¬ P.hard i j := by
    intro h
    have h' := (L.hard _ hi _ hj).mp h
    omega
  unfold ordered
  unfold length at hl
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,by omega,he,hn⟩
  · rw [min_eq_right h,max_eq_left h]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,by omega,P.outer.2.1 _ _ he,
      fun h => hn (P.symmetric _ _ h)⟩

theorem exists_inward (e : P.Soft) :
    L.inward e.val.1 e.val.2 ∨ L.inward e.val.2 e.val.1 := by
  obtain ⟨ha,hb,hl,_,h₁,h₂⟩ := L.incident e
  have h₃ := L.points _ ha _ h₁
  have h₄ := L.points _ hb _ h₂
  by_contra! hn
  unfold inward at hn
  push Not at hn
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := hn
  have hx'' := L.points _ ha _ hx
  have hy'' := L.points _ hb _ hy
  unfold segment at hx' hy'
  exact L.avoids _ ha _ hb x hx y hy hl (by omega) (by omega) (by omega)

def owner (e : P.Soft) : P.Vertex :=
  if L.inward e.val.1 e.val.2 then ⟨_,(L.incident e).1⟩ else ⟨_,(L.incident e).2.1⟩

def other (e : P.Soft) :=
  if L.inward e.val.1 e.val.2 then e.val.2 else e.val.1

theorem owned (e : P.Soft) :
    e.val = ordered (L.owner e).val (L.other e) ∧
      L.other e ∈ L.targets (L.owner e).val ∧ L.inward (L.owner e).val (L.other e) := by
  obtain ⟨_,_,h,_,h₁,h₂⟩ := L.incident e
  unfold owner other
  split
  · rename_i hi
    exact ⟨by simp [ordered,min_eq_left h.le,max_eq_right h.le],h₁,hi⟩
  · rename_i hi
    exact ⟨by simp [ordered,min_eq_right h.le,max_eq_left h.le],h₂,(L.exists_inward e).resolve_left hi⟩

theorem injective : Function.Injective L.owner := by
  intro e f h
  obtain ⟨he,he',hi⟩ := L.owned e
  obtain ⟨hf,hf',hj⟩ := L.owned f
  rw [h] at he he' hi
  have h₁ := hi _ hf'
  have h₂ := hj _ he'
  have hh : L.other e = L.other f := by unfold segment at h₁ h₂; omega
  exact Subtype.ext (he.trans ((congrArg (ordered (L.owner f).val) hh).trans hf.symm))

end Layout
end Reservations.Paths.Polygon.Problem
