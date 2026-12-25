import RecursiveTSP.Concentration

/-!
# Deterministic savings using the second cost moment

For L > 0 we may remove d(e) = c(e)x(e)/L from the LP, as every
off-diagonal distance is at most L. The resulting saving is the second
moment divided by L. This also gives a criterion for the numerical target
in terms of a single sum without any restriction on n.
-/

namespace RecursiveTSP

open Finset TSPGap

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ}

/-- The direct distance is at most the cost of any walk between distinct vertices. -/
theorem edge_le_walk (hc : IsMetric c) {G : SimpleGraph (Fin n)} {u v : Fin n}
    (w : G.Walk u v) (hne : u ≠ v) : c s(u,v) ≤ (w.edges.map c).sum := by
  induction w with
  | nil => exact False.elim (hne rfl)
  | @cons a b z _ q ih =>
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    by_cases h : b = z
    · subst z
      refine le_add_of_nonneg_right (List.sum_nonneg ?_)
      intro r hr
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
      exact hc.nonneg e
    exact (hc.triangle a b z).trans (add_le_add le_rfl (ih h))

/-- Each off-diagonal distance is bounded by every spanning tree cost. -/
theorem edge_le_tree (hc : IsMetric c) {T : Finset (Sym2 (Fin n))} (hT : IsSpanningTree n T)
    {e : Sym2 (Fin n)} (he : e ∈ edgeFinset n) : c e ≤ ∑ f ∈ T, c f := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [edgeFinset] using he
    obtain ⟨p, hp⟩ := hT.2.2.exists_isPath u v
    have hsub : p.edges.toFinset ⊆ T := by
      intro f hf
      have hg := p.edges_subset_edgeSet (List.mem_toFinset.mp hf)
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hg
      exact hg.1
    refine (edge_le_walk hc p huv).trans ?_
    rw [← List.sum_toFinset c hp.isTrail.edges_nodup]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hc.nonneg i)

/-- The LP objective also dominates all off-diagonal costs. -/
theorem edge_le_lp (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {e : Sym2 (Fin n)} (he : e ∈ edgeFinset n) : c e ≤ lpCost c x := by
  obtain ⟨T, hT, h⟩ := scaled_tree hn c hx
  have hL : 0 ≤ lpCost c x := Finset.sum_nonneg fun i _ => mul_nonneg (hc.nonneg i) (hx.1 i)
  exact (edge_le_tree hc hT he).trans (h.trans
    (mul_le_of_le_one_left hL (sub_le_self _ (by positivity))))

/-- A quantitative instance-dependent saving. Lean takes 0/0 = 0. -/
theorem moment_bound (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ 3 / 2 * lpCost c x -
        (∑ e ∈ edgeFinset n, (c e)^2 * x e) / lpCost c x := by
  let d := fun e => c e * x e / lpCost c x
  have hL : 0 ≤ lpCost c x := Finset.sum_nonneg fun i _ => mul_nonneg (hc.nonneg i) (hx.1 i)
  have hd : ∀ e ∈ edgeFinset n, 0 ≤ d e ∧ d e ≤ x e := by
    intro e he
    refine ⟨div_nonneg (mul_nonneg (hc.nonneg e) (hx.1 e)) hL, ?_⟩
    rcases hL.eq_or_lt with h | h
    · simpa only [d, ← h, div_zero] using hx.1 e
    · exact (div_le_iff₀ h).mpr (by
        rw [mul_comm (x e)]
        exact mul_le_mul_of_nonneg_right (edge_le_lp hn hc hx he) (hx.1 e))
  have hm : (∑ e ∈ edgeFinset n, d e) ≤ 1 := by
    unfold d
    rw [← Finset.sum_div]
    change lpCost c x / lpCost c x ≤ 1
    exact div_self_le_one (lpCost c x)
  have hid : lpCost c d = (∑ e ∈ edgeFinset n, (c e)^2 * x e) / lpCost c x := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => by unfold d; ring
  rw [← hid]
  exact remove_mass hn hc hx hd hm

/-- The target follows as soon as the unnormalized second moment is large enough. -/
theorem moment_target (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hm : 1e-7 * (lpCost c x)^2 ≤ ∑ e ∈ edgeFinset n, (c e)^2 * x e) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (3 / 2 - 1e-7) * lpCost c x := by
  obtain ⟨v,w,hw,hcost⟩ := moment_bound hn hc hx
  have hL : 0 ≤ lpCost c x := Finset.sum_nonneg fun i _ => mul_nonneg (hc.nonneg i) (hx.1 i)
  refine ⟨v, w, hw, hcost.trans ?_⟩
  rcases hL.eq_or_lt with h | h
  · simp [← h]
  · have hsave : (1e-7 : ℝ) * lpCost c x ≤
        (∑ e ∈ edgeFinset n, (c e)^2 * x e) / lpCost c x :=
      (le_div_iff₀ h).mpr (by linarith)
    linarith

end RecursiveTSP
