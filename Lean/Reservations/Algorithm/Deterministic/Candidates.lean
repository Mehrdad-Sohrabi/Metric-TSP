module

public import Deterministic.OptimizeTime
public import Deterministic.SelectionTime
import MetricTSP.Algorithm.EulerPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
## Deterministic programs for a family of repaired candidates

The combination theorem has two explicit premises. A generator must list
its candidates in polynomial time and prove their validity with one
sufficiently cheap candidate on positive LP instances.
-/

@[expose] public section

namespace Reservations
open MetricTSP Turing Turing.MultiTapeTM

theorem best_poly :
    ComputableInPolyTime (fun p : List ℕ × Menu => best p.1 p.2)
      (encPair natEncoding menuEncoding) natEncoding := by
  have hi := ComputableInPolyTime.fst natEncoding menuEncoding
  have hm := ComputableInPolyTime.snd natEncoding menuEncoding
  have he := ComputableInPolyTime.mapWith eulerShortcut_polyTime (header_poly.comp hi) hm
  have ht := (ComputableInPolyTime.cons natEncoding).comp ((baseline_poly.comp hi).prod he)
  exact choose_poly.comp (hi.prod ht)

/-- This endpoint is independent of how the repairs were generated. -/
theorem best_machine :
    Machine (encPair natEncoding menuEncoding) natEncoding
      (fun p : List ℕ × Menu => best p.1 p.2) ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ c : Fin n → Fin n → ℕ, IsMetric c →
      ∀ m, Valid n m →
        IsTour n (best (instanceList c) m) ∧
        ∀ t ∈ options (instanceList c) m, tourCost c (best (instanceList c) m) ≤ tourCost c t := by
  refine ⟨compile best_poly, ?_⟩
  intro n hn c hc m hv
  have hl := hkNumCities_le_length (instanceList c)
  rw [hkNumCities_instanceList] at hl
  exact best_spec hn c hc (getD_instanceList c) hl hv

def GenerationTime (G : Generator) : Prop :=
  ComputableInPolyTime G (encPair natEncoding vectorEncoding) menuEncoding

def GenerationBound (G : Generator) : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ c : Fin n → Fin n → ℕ, IsMetric c →
    ∀ xs : List ℚ, xs.length = (edgePairs n).length →
      IsHeldKarpFeasible (edgeVec n xs) →
      GoodMenu c (edgeVec n xs) (G (instanceList c, xs))

def withPoint (G : Generator) (p : MatrixInput × List ℚ) : List ℕ :=
  let v := normalize p.1
  best v (G (v, p.2))

def fromCosts (G : Generator) (p : MatrixInput) : List ℕ :=
  withPoint G (p, lpVector p)

theorem withPoint_poly {G : Generator} (hg : GenerationTime G) :
    ComputableInPolyTime (withPoint G) suppliedEncoding natEncoding := by
  have hi := normalize_poly.comp (ComputableInPolyTime.fst matrixEncoding vectorEncoding)
  have hx := ComputableInPolyTime.snd matrixEncoding vectorEncoding
  unfold GenerationTime at hg
  exact best_poly.comp (hi.prod (hg.comp (hi.prod hx)))

theorem fromCosts_poly {G : Generator} (hg : GenerationTime G) :
    ComputableInPolyTime (fromCosts G) matrixEncoding natEncoding :=
  (withPoint_poly hg).comp (ComputableInPolyTime.id'.prod lpVector_poly)

theorem withPoint_bound {G : Generator} (hg : GenerationBound G)
    {n : ℕ} (hn : 3 ≤ n) {c : Prices n} (hc : Metric c) {xs : List ℚ}
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    {y : Sym2 (Fin n) → ℝ} (hy : IsHeldKarpFeasible y)
    (hcmp : lpCost (realCost c) (edgeVec n xs) ≤ lpCost (realCost c) y) :
    Delivers c y (withPoint G (input c, xs)) := by
  change Delivers c y (best (normalize (input c)) (G (normalize (input c), xs)))
  rw [normalize_input]
  have hlen := hkNumCities_le_length (instanceList (intMatrix c))
  rw [hkNumCities_instanceList] at hlen
  have hcm := intMatrix_metric hc
  obtain ⟨ht, hb⟩ := best_bound hn _ hcm (getD_instanceList _) hlen hx (hg hn _ hcm xs hl hx)
  refine ⟨ht, unscale hn hc ht hy (hb.trans (mul_le_mul_of_nonneg_left ?_ margin_pos.le))⟩
  rw [lpCost_scaled hc, lpCost_scaled hc]
  exact mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg _)

/-- The same deterministic program certifies both inequalities for every
rational input table and every rational feasible point given with that table. -/
theorem withPoint_machine {G : Generator} (ht : GenerationTime G) (hb : GenerationBound G) :
    Machine suppliedEncoding natEncoding (withPoint G) ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ c : Prices n, Metric c →
      ∀ xs : List ℚ, xs.length = (edgePairs n).length → IsHeldKarpFeasible (edgeVec n xs) →
        Delivers c (edgeVec n xs) (withPoint G (input c, xs)) :=
  ⟨compile (withPoint_poly ht), fun hn _ hc _ hl hx => withPoint_bound hb hn hc hl hx hx le_rfl⟩

/-- Omitting the LP point from the input gives a single tour with a
simultaneous comparison against every feasible real LP point. -/
theorem fromCosts_machine {G : Generator} (ht : GenerationTime G) (hb : GenerationBound G) :
    Machine matrixEncoding natEncoding (fromCosts G) ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ c : Prices n, Metric c →
      ∀ y, IsHeldKarpFeasible y → Delivers c y (fromCosts G (input c)) := by
  refine ⟨compile (fromCosts_poly ht), ?_⟩
  intro n hn c hc y hy
  obtain ⟨hl, ho⟩ := lp_machine.2 hn c hc
  exact withPoint_bound hb hn hc hl ho.1 hy (ho.2 y hy)

end Reservations
