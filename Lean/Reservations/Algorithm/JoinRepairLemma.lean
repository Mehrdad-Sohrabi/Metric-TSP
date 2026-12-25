import JoinRepairTests

/-!
# Section 2, the simultaneous reservation lemma

A uniform deterministic polynomial-time machine is given the rational
metric, the multigraph left after reservation, and the indexed list
of replacements, shores and allowed labels. The LP vector, the reserved
labels and the upper estimates r_i serve only to state the guarantee.
-/

namespace Reservations.Price
open MetricTSP Finset
open RecursiveTSP.Pricing hiding Edges

variable {n m : ℕ} {F : Multiset (Sym2 (Fin n))} {a : TestsAt n m}

def TestsAt.missed (a : TestsAt n m) (J : Prim.Links n) : Finset (Fin m) :=
  univ.filter (fun i => Disjoint J (a.S i))

structure Conditions (a : TestsAt n m) (F : Multiset (Sym2 (Fin n))) : Prop where
  loopless : ∀ e ∈ F, ¬ e.IsDiag
  replacement : ∀ i, ¬ (a.rules.label i).IsDiag
  odd : ∀ i, Odd (crossings (a.U i) F)
  connects : ∀ J : Prim.Links n, (∀ e ∈ J, ¬ e.IsDiag) → TSPGap.IsJoin (oddSet F) J →
    (support (F + J.val + copies (a.missed J) a.rules.label)).Connected

lemma Conditions.admissible (h : Conditions a F) : Admissible a.rules F := by
  refine ⟨h.loopless,h.replacement,fun i => ?_,?_⟩
  · rw [a.bad_exact, Near.cuts_agree]
    exact sdiff_subset.trans (filter_subset _ _)
  intro J hj ho
  have hsub : a.missed J ⊆ triggered univ a.rules.B J := by
    intro i hi
    have hmiss := (mem_filter.mp hi).2
    obtain ⟨e,he,hu⟩ := join_crosses h.loopless hj ho (h.odd i)
    refine mem_filter.mpr ⟨mem_univ _,e,mem_inter.mpr ⟨he,?_⟩⟩
    rw [a.bad_exact]
    exact mem_sdiff.mpr ⟨hu,disjoint_left.mp hmiss he⟩
  refine (h.connects J hj ho).mono (SimpleGraph.fromEdgeSet_mono ?_)
  intro e he
  rcases Multiset.mem_add.mp he with hf|hr
  · exact Multiset.mem_add.mpr (.inl hf)
  obtain ⟨i,hi,heq⟩ := mem_copies.mp hr
  exact Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,hsub hi,heq⟩))

theorem reservation (hn : 3 ≤ n) {d : Prices n} (hd : Metric d)
    {x : Prim.Cost n} (hx : x ∈ TSPGap.subtourLP n)
    {es : Edges} (hr : Represents es F) (ha : Conditions a F)
    (reserved : Fin m → Sym2 (Fin n)) (r : Fin m → ℝ)
    (hcost : ∀ i, realCost d (a.rules.label i) ≤ r i) :
    ∃ ht : IsTour n (run (input d,es,a.raw)),
      cycleCost d ht ≤ cost (realCost d) (F + copies univ reserved) +
        TSPGap.lpCost (realCost d) x / 2 -
          ∑ i, (realCost d (reserved i) -
            r i * ∑ e ∈ TSPGap.cutEdges (a.U i) \ a.S i, x e) := by
  rw [a.run_input]
  obtain ⟨ht,hb⟩ := solve_spec hn hd hx hr ha.admissible
  have hsum : (∑ i, realCost d (a.rules.label i) * (∑ e ∈ a.rules.B i, x e)) ≤
      ∑ i, r i * (∑ e ∈ TSPGap.cutEdges (a.U i) \ a.S i, x e) := by
    apply sum_le_sum
    intro i _
    rw [a.bad_exact]
    exact mul_le_mul_of_nonneg_right (hcost i) (sum_nonneg (fun e _ => hx.1 e))
  refine ⟨ht,?_⟩
  rw [cost_add,cost_copies,sum_sub_distrib]
  linarith only [hb,hsum]

theorem reservation_machine :
    Machine jobEnc natEncoding run ∧
    ∀ {k t : ℕ}, 3 ≤ k → ∀ d : Prices k, Metric d →
      ∀ x ∈ TSPGap.subtourLP k, ∀ es : Edges, ∀ H : Multiset (Sym2 (Fin k)),
      Represents es H → ∀ b : TestsAt k t, Conditions b H →
      ∀ reserved : Fin t → Sym2 (Fin k), ∀ r : Fin t → ℝ,
      (∀ i, realCost d (b.rules.label i) ≤ r i) →
      ∃ ht : IsTour k (run (input d,es,b.raw)),
        cycleCost d ht ≤ cost (realCost d) (H + copies univ reserved) +
          TSPGap.lpCost (realCost d) x / 2 -
          ∑ i, (realCost d (reserved i) -
            r i * ∑ e ∈ TSPGap.cutEdges (b.U i) \ b.S i, x e) :=
  ⟨compile run_poly, fun hn _ hd _ hx _ _ hr _ ha => reservation hn hd hx hr ha⟩

end Reservations.Price
