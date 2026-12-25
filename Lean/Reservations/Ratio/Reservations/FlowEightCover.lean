import Reservations.Cover
import Reservations.FlowEight

/-!
# The signed projection from three covering chord lists

`Cover.Projection` asks for one chord list whose mask beats `pHat` times the
signed total. If three chord lists together detect every nonzero ordinary
row and every mark, the seven nonzero concatenations of them give exactly
`4/7` of each such row's weight on average (`FlowEight.exists_score`), and
`4/7 > pHat = 0.5453406`. No sign condition on the marks is needed.

In graph terms, three chord lists are three even subgraphs. The hypothesis
says that every non-bridge occurrence lies in one of them and that every group
has exactly one member in one of them: a nowhere-zero `ℤ₂³`-flow on the
occurrence graph whose values differ on the two members of each group.
-/

namespace Reservations.Cover

open Finset

variable {I K ρ J : Type}

theorem mask_append (column : J → ρ → Bool) (l l' : List J) (r : ρ) :
    mask column (l ++ l') r = (mask column l r ^^ mask column l' r) := by
  induction l with
  | nil => simp [mask]
  | cons j l ih => simp [mask, ih]

/-- The concatenation of the chord lists selected by `a`. -/
def mix3 (l : Fin 3 → List J) (a : Fin 3 → Bool) : List J :=
  (if a 0 then l 0 else []) ++ ((if a 1 then l 1 else []) ++ (if a 2 then l 2 else []))

theorem mask_mix3 (column : J → ρ → Bool) (l : Fin 3 → List J) (a : Fin 3 → Bool)
    (r : ρ) : mask column (mix3 l a) r = FlowEight.comb a (fun i => mask column (l i) r) := by
  unfold mix3 FlowEight.comb
  rw [mask_append, mask_append]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> simp [mask]

variable [DecidableEq ρ] [Fintype ρ] [Zero ρ]

/-- Three chord lists that detect every nonzero ordinary row and every mark
give the signed projection inequality at `pHat`, for every signed weight. -/
theorem projection_of_triple (R : Rows I K ρ) (column : J → ρ → Bool)
    (l : Fin 3 → List J)
    (hcov : ∀ r : ρ, r ≠ 0 → (R.Ordinary r ∨ ∃ i, R.mark i = r) →
      ∃ k, mask column (l k) r = true) :
    Projection R (mask column) := by
  intro w _ hz
  have hcover : ∀ r ∈ (univ.erase (0 : ρ)), w r ≠ 0 →
      ∃ i, mask column (l i) r = true := by
    intro r hr hw
    refine hcov r (Finset.ne_of_mem_erase hr) ?_
    by_contra h
    push Not at h
    exact hw (hz r h.1 (fun i hi => h.2 i hi))
  obtain ⟨y, hy⟩ := FlowEight.exists_score (𝕜 := ℝ) (univ.erase 0) w (mask column) l
    (mix3 l) (fun a r => mask_mix3 column l a r) hcover
    (c := pHat) (by norm_num [pHat]) (by norm_num [pHat])
  exact ⟨y, by simpa [FlowEight.bitK, bit] using hy⟩

end Reservations.Cover

#print axioms Reservations.Cover.projection_of_triple
