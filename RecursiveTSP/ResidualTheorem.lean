import RecursiveTSP.BuildBlocks
import RecursiveTSP.GridAssembly
import RecursiveTSP.ScheduleTree
import RecursiveTSP.TerminalCount

/-!
# The grid and deletion alternative

Every schedule obtained by the priority rule gives its own feasible
forest plan and residual blocks. Either deletion already achieves the
desired bound or the resulting hierarchy has a large marked family.
-/
noncomputable section
namespace RecursiveTSP
open TSPGap Finset Price

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : d.Region}

theorem Price.Grid.Region.Schedule.exists_blocks (q : R.Schedule R.children)
    (hx : x ∈ subtourLP n) (r : Fin n) : Nonempty (Grid.Region.Blocks q r) := by
  obtain ⟨D⟩ := Exposure.decompose R.graph q.survive
  exact q.blocks_of_terminals D hx r (q.terminal_bound D hx)

theorem residual_construction : ResidualConstruction := by
  intro n hn c x _ hx _ r _ _ _ _ _ d _
  let P := Grid.Schedules.make d hx
  exact ⟨P,fun R => (P.localPlan R).exists_blocks hx r.u₀,⟨P.forestPlan hn⟩⟩

theorem local_decomposition : LocalDecomposition :=
  local_of_residual residual_construction

/-- Proposition 6.1 together with both deletion branches, at the original
LP cost. This statement has no restriction on the number of vertices
beyond the usual minimum for the TSP. -/
theorem tour_or_marking (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (r : RootEdge n) (h₁ : x r.edge = 1) (h₀ : c r.edge = 0) :
    TourLE c (target * lpCost c x) ∨
      ∃ m : Marking c x r.u₀, 0.936 * lpCost c x ≤ (m.bundles hx).floors := by
  obtain ⟨T,hT⟩ := exists_isKruskal (by omega : 2 ≤ n) (-c)
  rcases le_total (1e-7 * lpCost c x) (priceGap c x T) with h | h
  · left
    rw [target_eq]
    unfold priceGap at h
    exact cheap_tree hn hc hx hT.1 (by linarith only [h])
  obtain ⟨d,hd⟩ := Grid.exists_good (by omega) hT hc.nonneg hx
  obtain ⟨μ,hμ⟩ := exists_maxEntropy_treeDist hx r h₁
  let P := Grid.Schedules.make d hx
  let b := fun R => Classical.choice ((P.localPlan R).exists_blocks hx r.u₀)
  let a := (P.localAccounts b hT hμ h₀).toGridAccounts hc hx hT
  let plan := a.assemble hc hT hμ h₀ (fun _ => rfl) (fun _ => rfl) (P.forestPlan hn)
  exact (plan.alternatives hn hc (free_root_cost x r h₀).le hd h).imp_right
    (fun hf => ⟨plan.marks,hf⟩)

end RecursiveTSP
