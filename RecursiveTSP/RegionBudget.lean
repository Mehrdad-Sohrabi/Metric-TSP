import RecursiveTSP.Proposals

/-!
# Linking tested regions to the price ledger

Each tested merge uses its own expected credit from the same sampled
tree law. Untested merges carry zero credit. Reindexing the sum permits
the common exterior plans to pay every weighted entry simultaneously.
-/

noncomputable section
namespace RecursiveTSP.RegionScore
open TSPGap Finset Price

variable {n k : ℕ} {c x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}
  {H : LaminarTree n} {u : Fin k → Merge}

namespace ProposalRegion
variable (a : ProposalRegion c x y μ H)

/-- Capped exterior mass in the original LP. -/
def A : ℝ := ∑ i, min (pairSum x (a.U i) a.Pᶜ) 0.013

theorem A_eq : a.A = ∑ i, min (pairSum y (a.U i) a.Pᶜ) 0.013 := by
  apply sum_congr rfl
  intro i _
  rw [a.agree]

theorem q_nonneg : 0 ≤ a.q := by
  rw [← a.value_expect]
  exact sum_nonneg fun T _ => mul_nonneg (μ.prob_nonneg T) (a.value_nonneg T)

/-- The three exterior obligations of a tested merge. -/
theorem merge_fields :
    0 ≤ a.q ∧ a.A ≤ 2 + excess y a.P ∧
    (1 - excess y a.P / 2) * (a.A - excess y a.P / 2) ≤
      9 * (3 + excess y a.P) * a.q := by
  rw [a.A_eq]
  exact ⟨a.q_nonneg, (sum_le_sum fun _ _ => min_le_left _ _).trans
    (total_exterior μ a.eligible a.apart), tree_merge_test a.test a.eligible a.apart⟩

end ProposalRegion

def testedIndex (u : Fin k → Merge) : Finset (Fin k) :=
  univ.filter fun i => (u i).root = 0 ∧ (u i).e < 2

@[simp] theorem mem_testedIndex {i : Fin k} :
    i ∈ testedIndex u ↔ (u i).root = 0 ∧ (u i).e < 2 := by
  simp [testedIndex]

/-- Match all tested ledger entries to distinct actual regions. -/
structure ProposalBatch (c x y : Sym2 (Fin n) → ℝ) (μ : TreeDist n y)
    (H : LaminarTree n) (u : Fin k → Merge) where
  region : ↥(testedIndex u) → ProposalRegion c x y μ H
  unique : Function.Injective fun i => (region i).P
  price : ∀ i, (u i.val).s = (region i).s
  gain : ∀ i, (u i.val).q = (region i).q
  excess_eq : ∀ i, (u i.val).e = excess y (region i).P
  cap_eq : ∀ i, (u i.val).A = (region i).A
  other : ∀ i, i ∉ testedIndex u → (u i).q = 0

namespace ProposalBatch
variable (F : ProposalBatch c x y μ H u)

theorem total_eq :
    total u Merge.q = ∑ i, (F.region i).s * (F.region i).q := by
  unfold total
  calc
    _ = ∑ i ∈ testedIndex u, (u i).s * (u i).q := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      rw [F.other i hi, mul_zero]
    _ = ∑ i : ↥(testedIndex u), (u i.val).s * (u i.val).q :=
      sum_subtype _ (fun _ => Iff.rfl) _
    _ = _ := sum_congr rfl fun i _ => by rw [F.price i, F.gain i]

include F in
/-- The exterior and score fields needed by the full grid plan. -/
theorem plans :
    ∃ p : ∀ T, μ.prob T ≠ 0 → ExteriorPlan c x T,
      total u Merge.q ≤ ExteriorPlan.meanScore μ p := by
  rw [F.total_eq]
  exact ProposalRegion.plans F.region F.unique

end ProposalBatch
end RecursiveTSP.RegionScore
