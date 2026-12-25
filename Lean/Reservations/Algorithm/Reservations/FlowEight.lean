import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seven combinations of three binary functionals

Suppose three binary functionals together detect every row of nonzero weight:
for each such row at least one functional reads `true`. Their seven nonzero
combinations then read `true` on each such row exactly four times. Averaging
gives a combination whose score is at least `4/7` of the signed total weight.

This is the generic half of a route to the signed projection of Section 13.
It needs no graph theory. The remaining input is a triple of even subgraphs
that detects every ordinary row and every mark (a nowhere-zero `ℤ₂³` flow
whose values differ on the two members of each group).
-/

namespace Reservations.FlowEight

open Finset

/-- The parity read by the combination `a` of three functionals on a row whose
three individual readings are `v`. -/
def comb (a v : Fin 3 → Bool) : Bool :=
  (a 0 && v 0) ^^ ((a 1 && v 1) ^^ (a 2 && v 2))

/-- The seven nonzero combinations. -/
def nonzero : Finset (Fin 3 → Bool) := univ.filter (fun a => a ≠ fun _ => false)

theorem card_nonzero : nonzero.card = 7 := by decide

theorem nonzero_nonempty : nonzero.Nonempty := ⟨fun _ => true, by decide⟩

/-- A nonzero reading pattern is detected by exactly four of the seven
nonzero combinations. -/
theorem count_four : ∀ v : Fin 3 → Bool, v ≠ (fun _ => false) →
    (nonzero.filter (fun a => comb a v = true)).card = 4 := by
  decide

theorem comb_zero (v : Fin 3 → Bool) : comb (fun _ => false) v = false := by
  simp [comb]

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The real indicator of a Boolean. -/
def bitK (b : Bool) : 𝕜 := if b then 1 else 0

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem sum_bitK (v : Fin 3 → Bool) (hv : v ≠ fun _ => false) :
    ∑ a ∈ nonzero, (bitK (comb a v) : 𝕜) = 4 := by
  have h := count_four v hv
  unfold bitK
  rw [Finset.sum_boole, h]
  norm_num

/-- Averaging over the seven nonzero combinations. -/
theorem exists_four_sevenths {ρ : Type*} (s : Finset ρ) (w : ρ → 𝕜)
    (pat : ρ → Fin 3 → Bool) (hpat : ∀ r ∈ s, w r ≠ 0 → pat r ≠ fun _ => false) :
    ∃ a ∈ nonzero, (4/7 : 𝕜) * ∑ r ∈ s, w r ≤
      ∑ r ∈ s, w r * bitK (comb a (pat r)) := by
  have key : ∑ a ∈ nonzero, ∑ r ∈ s, w r * (bitK (comb a (pat r)) : 𝕜) =
      ∑ r ∈ s, w r * 4 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [← Finset.mul_sum]
    by_cases hw : w r = 0
    · simp [hw]
    · rw [sum_bitK _ (hpat r hr hw)]
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le nonzero_nonempty
    (f := fun _ => (4/7 : 𝕜) * ∑ r ∈ s, w r)
    (g := fun a => ∑ r ∈ s, w r * (bitK (comb a (pat r)) : 𝕜)) (by
      rw [key, Finset.sum_const, card_nonzero, ← Finset.sum_mul, nsmul_eq_mul]
      push_cast
      linarith)
  exact ⟨a, ha, hle⟩

/-- The signed comparison with any coefficient `c ∈ [0, 4/7]`. A negative total
uses the zero combination. -/
theorem exists_score {ρ Y : Type*} (s : Finset ρ) (w : ρ → 𝕜) (hit : Y → ρ → Bool)
    (y : Fin 3 → Y) (mix : (Fin 3 → Bool) → Y)
    (hmix : ∀ a r, hit (mix a) r = comb a (fun i => hit (y i) r))
    (hcover : ∀ r ∈ s, w r ≠ 0 → ∃ i, hit (y i) r = true)
    {c : 𝕜} (hc : c ≤ 4/7) (hc0 : 0 ≤ c) :
    ∃ y', c * ∑ r ∈ s, w r ≤ ∑ r ∈ s, w r * bitK (hit y' r) := by
  by_cases hS : 0 ≤ ∑ r ∈ s, w r
  · obtain ⟨a, -, ha⟩ := exists_four_sevenths s w (fun r i => hit (y i) r) (by
      intro r hr hw h
      obtain ⟨i, hi⟩ := hcover r hr hw
      exact absurd (congrFun h i) (by simp [hi]))
    refine ⟨mix a, ?_⟩
    simp_rw [hmix]
    exact le_trans (mul_le_mul_of_nonneg_right hc hS) ha
  · refine ⟨mix (fun _ => false), ?_⟩
    have h0 : ∀ r, (bitK (hit (mix (fun _ => false)) r) : 𝕜) = 0 := by
      intro r; rw [hmix, comb_zero]; rfl
    simp only [h0, mul_zero, Finset.sum_const_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hc0 (not_le.mp hS).le

end Reservations.FlowEight

#print axioms Reservations.FlowEight.exists_score
