import RecursiveTSP.GridProposals
import RecursiveTSP.GridAccounts

/-!
# The exterior account of an actual price grid

The ledger can be indexed by any enumeration of the merging regions.
The tested ones are exactly those avoiding the root whose parent cut
has mass less than four. A single joint family of plans suffices to
realize their total credit.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid
open TSPGap Finset RegionScore

variable {n k : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x}
  {r : RootEdge n} {μ : TreeDist n (r.restrict x)}

namespace Region
variable (R : Region d)

/-- The capped exterior mass bound also covers untested regions. -/
theorem capped_le (hx : x ∈ subtourLP n) {C : Finset (Shore n)} (hC : C ⊆ R.children) :
    ∑ U ∈ C, min (pairSum x U R.Pᶜ) 0.013 ≤ cutSum x R.P := by
  have hp : (↑C : Set (Shore n)).PairwiseDisjoint id :=
    fun _ hu _ hv hne => R.children_disjoint (hC hu) (hC hv) hne
  have hu : C.biUnion id ⊆ R.P := by
    intro v hv
    obtain ⟨U,hU,hv⟩ := mem_biUnion.mp hv
    exact (R.mem_children.mp (hC hU)).2 hv
  rw [cutSum_eq_pairSum]
  refine (sum_le_sum fun U _ => min_le_left (pairSum x U R.Pᶜ) 0.013).trans ?_
  unfold pairSum
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun u => ∑ v ∈ R.Pᶜ, x s(u,v))
    hu (fun _ _ _ => sum_nonneg fun _ _ => hx.1 _)
  rw [sum_biUnion hp] at hh
  exact hh

/-- Credit of a region per unit price. The test and its probabilities use
the root-restricted tree law, and the cut test uses the original LP. -/
def expected (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ)
    (hc : c r.edge = 0) : ℝ :=
  if h : r.u₀ ∉ R.P ∧ cutSum x R.P - 2 < 2
  then (R.proposalRegion hx hμ h.1 hc h.2).q else 0

theorem expected_fields (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ)
    (hc : c r.edge = 0) :
    let q := R.expected hx hμ hc
    let e := cutSum x R.P - 2
    let A := ∑ U ∈ R.candidates, min (pairSum x U R.Pᶜ) 0.013
    0 ≤ q ∧ A ≤ 2 + e ∧ (r.u₀ ∉ R.P → e < 2 →
      (1 - e / 2) * (A - e / 2) ≤ 9 * (3 + e) * q) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold expected
    split
    · exact ProposalRegion.q_nonneg _
    · exact le_rfl
  · rw [show 2 + (cutSum x R.P - 2) = cutSum x R.P by ring]
    exact R.capped_le hx (fun _ h => (R.mem_candidates.mp h).1)
  · intro hr he
    have ht := (R.proposalRegion hx hμ hr hc he).merge_fields.2.2
    change (1 - (cutSum (r.restrict x) R.P - 2) / 2) *
      ((R.proposalRegion hx hμ hr hc he).A - (cutSum (r.restrict x) R.P - 2) / 2) ≤
      9 * (3 + (cutSum (r.restrict x) R.P - 2)) * _ at ht
    rw [R.restrict_cut hr hc, R.proposal_A] at ht
    rw [expected, dite_eq_left (And.intro hr he)]
    exact ht

end Region

variable {u : Fin k → Merge}
  (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ) (hc : c r.edge = 0)
  (e : Fin k ≃ Region d)
  (price : ∀ i, (u i).s = d.s (e i).level)
  (equality : ∀ i, (u i).e = cutSum x (e i).P - 2)
  (root : ∀ i, (u i).root = if r.u₀ ∈ (e i).P then 1 else 0)
  (gain : ∀ i, (u i).q = (e i).expected hx hμ hc)
  (cap : ∀ i, (u i).A = ∑ U ∈ (e i).candidates, min (pairSum x U (e i).Pᶜ) 0.013)

include hx hμ hc price equality root gain cap in
theorem exterior_plans :
    ∃ p : ∀ T, μ.prob T ≠ 0 → ExteriorPlan c x T,
      total u Merge.q ≤ ExteriorPlan.meanScore μ p := by
  have ok (i : Fin k) : i ∈ testedIndex u ↔
      r.u₀ ∉ (e i).P ∧ cutSum x (e i).P - 2 < 2 := by
    rw [mem_testedIndex, root i, equality i]
    by_cases h : r.u₀ ∈ (e i).P <;> simp [h]
  have ht (i : ↥(testedIndex u)) := (ok i.val).mp i.property
  let F : ProposalBatch c x (r.restrict x) μ d.fullTree u := {
    region := fun i => (e i.val).proposalRegion hx hμ (ht i).1 hc (ht i).2
    unique := by
      intro i j he
      exact Subtype.ext (e.injective (Region.P_injective he))
    price := fun i => price i.val
    gain := fun i => by rw [gain i.val, Region.expected, dite_eq_left (ht i)]
    excess_eq := fun i => by
      change _ = cutSum (r.restrict x) (e i.val).P - 2
      rw [Region.restrict_cut _ (ht i).1 hc, equality]
    cap_eq := fun i => by rw [cap i.val, Region.proposal_A]
    other := fun i hi => by rw [gain i, Region.expected, dite_eq_right (mt (ok i).mpr hi)]
  }
  exact F.plans

end RecursiveTSP.Price.Grid

namespace RecursiveTSP.GridAccounts
open TSPGap Finset Price

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {T : Labels n}
  {r : RootEdge n} {μ : TreeDist n (r.restrict x)} {hx : x ∈ subtourLP n}

/-- A grid ledger with the actual capped masses and expected credits
gives a grid plan as soon as the pair-removal plan is supplied. -/
def assemble (a : GridAccounts c x T d hx r.u₀) (hc : IsMetric c)
    (hT : IsKruskal (-c) T) (hμ : IsMaxEntropyLimit μ) (hfree : c r.edge = 0)
    (gain : ∀ i, (a.data.u i).q = (a.e i).expected hx hμ hfree)
    (cap : ∀ i, (a.data.u i).A =
      ∑ U ∈ (a.e i).candidates, min (pairSum x U (a.e i).Pᶜ) 0.013)
    (removal : Pricing.ForestPlan c x a.data.p) : GridPlan c x T d μ hx r.u₀ :=
  let h := Grid.exterior_plans hx hμ hfree a.e a.price a.equality a.root gain cap
  a.toPlan hc hT μ (Classical.choose h) (Classical.choose_spec h) removal

end RecursiveTSP.GridAccounts
