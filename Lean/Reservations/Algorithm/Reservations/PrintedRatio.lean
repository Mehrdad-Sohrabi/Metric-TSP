import Reservations.RationalBridge
import RecursiveTSP.Ratio
import Reservations.Branches

/-!
# A common target for the combinatorial proof and an algorithm

The supremum in the first main statement ranges over every size n ≥ 3.
The ratio omits zero denominators. The underlying tour comparison below
also applies at zero. A single uniform constant strictly smaller than the
printed decimal is used before taking the supremum.
-/
noncomputable section
namespace Reservations.Public
open TSPGap RecursiveTSP

theorem uniform_eq : Reservations.uniform = 3/2 - 4350669/43317200000 := by
  norm_num [Reservations.uniform, Column.margin, Column.lower, Column.upper]

theorem ratio_from_cycles {r : ℝ} (hr : 0 < r)
    (h : ∀ n : ℕ, 3 ≤ n → OnRational n r) :
    RecursiveTSP.integralityRatio Set.univ ≤ r := by
  apply ratio_le hr.le
  intro n _ hn c hc
  exact RoundsAt.opt (fun _ hx => real_tour_of_rational_cycles hn (h n hn) hc hx)
    hn hc hr

/-- The exact residual hypothesis starts at 9,957 cities. It may be proved
by a program or by constructing just a cyclic order. -/
theorem unrestricted_of_large
    (large : ∀ n : ℕ, 9957 ≤ n →
      OnRational n (3/2 - 4350669/43317200000)) :
    RecursiveTSP.integralityRatio Set.univ < 1499899562692/1000000000000 := by
  refine lt_of_le_of_lt (ratio_le uniform_pos.le ?_) uniform_lt
  intro n _ hn c hc
  apply RoundsAt.opt _ hn hc uniform_pos
  intro x hx
  by_cases small : n ≤ 9956
  · exact small_uniform hn hc hx small
  · rw [uniform_eq]
    exact real_tour_of_rational_cycles hn (large n (by omega)) hc hx

/-- The same conclusion with the numerator, denominator and size range visible. -/
theorem ratio_written_out :
    RecursiveTSP.integralityRatio Set.univ =
      sSup {q : ℝ | ∃ (n : ℕ) (c : Sym2 (Fin n) → ℝ), 3 ≤ n ∧ IsMetric c ∧
        0 < sInf {v : ℝ | ∃ x ∈ subtourLP n, lpCost c x = v} ∧
        sInf {v : ℝ | ∃ (i : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk i i),
          w.IsHamiltonianCycle ∧ tourCost c w = v} /
          sInf {v : ℝ | ∃ x ∈ subtourLP n, lpCost c x = v} = q} := by
  unfold integralityRatio ratios lpOpt tourOpt tourValues lpValues
  congr 1
  ext q
  constructor
  · rintro ⟨n, _, hn, c, hc, hp, hq⟩
    exact ⟨n,c,hn,hc,hp,hq⟩
  · rintro ⟨n, c, hn, hc, hp, hq⟩
    exact ⟨n,Set.mem_univ _,hn,c,hc,hp,hq⟩

end Reservations.Public
