import CloudCoverDegrees

/-! Collapsing an optimal simple join. There is no promise on
the tie breaking of the solver. A single unlisted simple edge is
strictly dearer than all listed occurrences together. -/
noncomputable section
namespace Reservations.Paper.SignedJoin
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 8000

structure Best {N : ℕ} (w : Sym2 (Fin N) → ℝ)
    (D H : Finset (Sym2 (Fin N))) : Prop where
  join : IsJoin (oddVerts D) H
  optimal : ∀ J : Finset (Sym2 (Fin N)), (∀ e ∈ J, ¬e.IsDiag) →
    IsJoin (oddVerts D) J → (∑ e ∈ H, w e) ≤ ∑ e ∈ J, w e

structure Cheapest {V E : Type} [Fintype V] (G : MGraph V E)
    (w : E → ℝ) (D H : Finset E) : Prop where
  join : G.IsJoin (G.odd D) H
  optimal : ∀ J, G.IsJoin (G.odd D) J → (∑ e ∈ H, w e) ≤ ∑ e ∈ J, w e

namespace Layout
variable {V E : Type} {G : MGraph V E} {n k : ℕ} (A : Layout G n k)
  {H : Finset (Sym2 (Fin (n+k)))} {D : Finset E}

variable [Fintype E]
def pull (H : Finset (Sym2 (Fin (n+k)))) (b : Bool) :=
  univ.filter fun e => A.arm b e ∈ H

theorem pull_mem (h : Finset (Sym2 (Fin (n+k)))) (b : Bool) (e : E) :
    e ∈ A.pull h b ↔ A.arm b e ∈ h := by simp [pull]

theorem recover (sub : H ⊆ A.lift univ) :
    A.halves (A.pull H false) (A.pull H true) = H := by
  ext z
  constructor
  · intro hz
    rcases mem_union.mp hz with hl|hr
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hl
      exact (A.pull_mem ..).mp he
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    exact (A.pull_mem ..).mp he
  intro hz
  rcases mem_union.mp (sub hz) with hl|hr
  · obtain ⟨e,_,rfl⟩ := mem_image.mp hl
    exact mem_union.mpr (.inl (mem_image_of_mem _ ((A.pull_mem ..).mpr hz)))
  obtain ⟨e,_,rfl⟩ := mem_image.mp hr
  exact mem_union.mpr (.inr (mem_image_of_mem _ ((A.pull_mem ..).mpr hz)))

theorem restore (sub : H ⊆ A.lift univ) (hj : IsJoin (oddVerts (A.lift D)) H) :
    A.lift (A.pull H false) = H := by
  have eq := A.recover sub
  have same : A.pull H true = A.pull H false := by
    ext i
    have hh : A.mid i ∉ oddVerts H := by
      rw [show oddVerts H = oddVerts (A.lift D) from hj]
      exact A.mid_even D i
    replace hh : ¬Odd (degreeIn H (A.mid i)) := fun h => hh (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [← eq,A.midpoint_degree,Nat.odd_iff] at hh
    by_cases h₁ : i ∈ A.pull H false <;> by_cases h₂ : i ∈ A.pull H true <;>
      simp [h₁,h₂] at hh ⊢
  rwa [same] at eq

structure Pricing (w : E → ℝ) (c : Sym2 (Fin (n+k)) → ℝ) : Prop where
  first : ∀ i, c (A.arm false i) = w i
  last : ∀ i, c (A.arm true i) = 0
  high : ∀ z, z ∉ A.lift univ → (∑ i, w i) < c z
  nn : ∀ z, 0 ≤ c z

variable {A} {w : E → ℝ} {c : Sym2 (Fin (n+k)) → ℝ}

theorem Pricing.price (p : A.Pricing w c) (S : Finset E) :
    (∑ z ∈ A.lift S, c z) = ∑ e ∈ S, w e := by
  rw [lift,A.sum_halves]
  simp [p.first,p.last]

theorem Pricing.sub (p : A.Pricing w c) (h : Best c (A.lift D) H) :
    H ⊆ A.lift univ := by
  intro z hz
  by_contra hs
  have upper := h.optimal (A.lift D) (A.loopless D D) rfl
  rw [p.price] at upper
  have nn (i : E) : 0 ≤ w i := (p.first i) ▸ p.nn (A.arm false i)
  have le := sum_le_sum_of_subset_of_nonneg (f:=w) (subset_univ D) (fun i _ _ => nn i)
  exact (p.high z hs).not_ge ((single_le_sum (f:=c) (fun i _ => p.nn i) hz).trans (upper.trans le))

theorem Pricing.cheapest [Fintype V] (p : A.Pricing w c) (h : Best c (A.lift D) H) :
    Cheapest G w D (A.pull H false) := by
  have eq := A.restore (p.sub h) h.join
  constructor
  · apply (A.lifted_iff ..).mp
    rw [eq]
    exact h.join
  intro J hj
  have he := h.optimal (A.lift J) (A.loopless J J) ((A.lifted_iff ..).mpr hj)
  rw [← p.price,eq]
  exact he.trans_eq (p.price J)

end Layout
end Reservations.Paper.SignedJoin
#print axioms Reservations.Paper.SignedJoin.Layout.Pricing.cheapest
