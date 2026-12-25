import Christofides
import LPAgreement

/-!
# Certified performance against every feasible subtour vector

The executable depends only on the prices. The LP point is universally
quantified, may have real entries and need not be optimal. The all-size
factor is 3/2 − 1/n. A sufficiently cheap spanning tree improves this to
the paper's decimal guarantee at any size.
-/

namespace Reservations.Christofides
open MetricTSP Turing Turing.MultiTapeTM
variable {n : ℕ} {b : Prices n} {x : Prim.Cost n}

lemma join_conversion {O : Finset (Fin n)} {J : Prim.Links n}
    (hJ : ∀ e ∈ J, ¬ e.IsDiag) (h : TSPGap.IsJoin O J) :
    IsOJoin (completeEdges (Fin n)) O J := by
  refine ⟨fun _ he => mem_completeEdges.mpr (hJ _ he), fun v => ?_⟩
  rw [← (show TSPGap.oddVerts J = O from h), TSPGap.oddVerts, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have he : TSPGap.degreeIn J v = degreeIn J v := by
    unfold TSPGap.degreeIn degreeIn
    congr 1
  rw [he]

theorem minimum_half {d : Prim.Cost n} (hd : ∀ e, 0 ≤ d e)
    {O : Finset (Fin n)} {es : Edges} {M : Prim.Links n}
    (hm : Parity.Minimum d O es M) (ho : Even O.card) (hx : x ∈ TSPGap.subtourLP n) :
    ∑ e ∈ M, d e ≤ TSPGap.lpCost d x / 2 := by
  obtain ⟨J,hJ,hpar,hcost⟩ := RecursiveTSP.half_join hx ho hd
  exact (hm.minimal J (join_conversion hJ hpar)).trans hcost

theorem comparative (hn : 3 ≤ n) (hb : Metric b) (hx : x ∈ TSPGap.subtourLP n) :
    ∃ ht : IsTour n (solve (input b)), ∀ T : Prim.Links n, (Prim.graph T).Connected →
      cycleCost b ht ≤ (∑ e ∈ T, realCost b e) + TSPGap.lpCost (realCost b) x / 2 := by
  obtain ⟨ht,F,M,hF,hM,hcost⟩ := solve_spec hb hn
  have hhalf := minimum_half (real_metric hb).1 hM
    (even_card_oddVertices hF.spanning.1) hx
  exact ⟨ht,fun T hT => hcost.trans (add_le_add (hF.minimal T hT) hhalf)⟩

theorem finite_bound (hn : 3 ≤ n) (hb : Metric b) (hx : x ∈ TSPGap.subtourLP n) :
    ∃ ht : IsTour n (solve (input b)),
      cycleCost b ht ≤ (3 / 2 - 1 / (n : ℝ)) * TSPGap.lpCost (realCost b) x := by
  obtain ⟨ht,hcost⟩ := comparative hn hb hx
  obtain ⟨T,hT,hle⟩ := RecursiveTSP.scaled_tree hn (realCost b) hx
  exact ⟨ht, by linarith only [hcost T hT.2.2, hle]⟩

def CheapTree (b : Prices n) (x : Prim.Cost n) : Prop :=
  ∃ T : Prim.Links n, (Prim.graph T).Connected ∧
    (∑ e ∈ T, realCost b e) ≤ (1 - 4350669 / 43317200000) * TSPGap.lpCost (realCost b) x

theorem cheap_tree (hn : 3 ≤ n) (hb : Metric b) (hx : x ∈ TSPGap.subtourLP n)
    (h : CheapTree b x) :
    ∃ ht : IsTour n (solve (input b)),
      Bound (cycleCost b ht) (TSPGap.lpCost (realCost b) x) := by
  obtain ⟨ht,hcost⟩ := comparative hn hb hx
  obtain ⟨T,hT,hle⟩ := h
  have hp : 0 ≤ TSPGap.lpCost (realCost b) x :=
    Finset.sum_nonneg fun e _ => mul_nonneg ((real_metric hb).1 e) (hx.1 e)
  exact ⟨ht,to_target hp (by unfold margin; linarith only [hcost T hT, hle])⟩

/-- One machine for every city count and every rational metric. -/
theorem all_sizes_machine :
    Machine matrixEncoding natEncoding solve ∧
    ∀ {k : ℕ}, 3 ≤ k → ∀ c : Prices k, Metric c → ∀ y ∈ TSPGap.subtourLP k,
      ∃ ht : IsTour k (solve (input c)),
        cycleCost c ht ≤ (3 / 2 - 1 / (k : ℝ)) * TSPGap.lpCost (realCost c) y ∧
        (CheapTree c y →
          Bound (cycleCost c ht) (TSPGap.lpCost (realCost c) y)) := by
  refine ⟨compile solve_poly, ?_⟩
  intro k hn c hc y hy
  obtain ⟨ht,hbound⟩ := finite_bound hn hc hy
  refine ⟨ht,hbound,fun h => ?_⟩
  exact (cheap_tree hn hc hy h).choose_spec

theorem supplied_machine :
    Machine suppliedEncoding natEncoding (fun p => solve p.1) ∧
    ∀ {k : ℕ}, 3 ≤ k → ∀ c : Prices k, Metric c → ∀ xs : List ℚ,
      IsHeldKarpFeasible (edgeVec k xs) →
      ∃ ht : IsTour k (solve (input c)),
        cycleCost c ht ≤ (3 / 2 - 1 / (k : ℝ)) * lpCost (realCost c) (edgeVec k xs) ∧
        (CheapTree c (edgeVec k xs) → Delivers c (edgeVec k xs) (solve (input c))) := by
  refine ⟨compile (solve_poly.comp (ComputableInPolyTime.fst matrixEncoding vectorEncoding)), ?_⟩
  intro k hn c hc xs hx
  obtain ⟨ht,hcost,hb⟩ := all_sizes_machine.2 hn c hc _ (Near.feasible_gap hx)
  rw [Near.prices_agree] at hcost hb
  exact ⟨ht,hcost,fun h => ⟨ht,hb h⟩⟩

end Reservations.Christofides
