import RecursiveTSP.Twins
import RecursiveTSP.Ratio
import RecursiveTSP.Hierarchy
import RecursiveTSP.GridCharges
import RecursiveTSP.ExteriorPlan
import RecursiveTSP.Forest
import RecursiveTSP.Acceptance
import RecursiveTSP.Assignment

/-!
# Reduction of the target to the grid construction

There is no upper bound on n in the reduction. The construction obligation
is an explicit premise. No existence of this data is assumed as an axiom.
-/
noncomputable section
namespace RecursiveTSP
open Finset TSPGap Price
variable {n : ℕ} {c x y : Sym2 (Fin n) → ℝ} {r : Fin n}

def priceGap (c x : Sym2 (Fin n) → ℝ) (T : Labels n) : ℝ :=
  lpCost c x - ∑ e ∈ T, c e

/-- Data at a single price grid. The tests on the lower and upper sums
are against the actual cells of the graph at each threshold. -/
structure GridPlan (c x : Sym2 (Fin n) → ℝ) (T : Labels n) (d : Grid c x)
    (μ : TreeDist n y) (hx : x ∈ subtourLP n) (r : Fin n) where
  marks : Marking c x r
  data : Accounts (lpCost c x) (marks.bundles hx).floors
  levels : Finset ℤ
  treeCost : (∑ i, (data.u i).mst) = ∑ e ∈ T, c e
  gridCost : data.H = d.H
  lower : total data.u Merge.E₀ + total data.u Merge.E₁ + (∑ i, (data.p i).s * (data.p i).e)
    + data.Edis + data.Mplus + 2*data.S₀ ≤
    (∑ i ∈ levels, d.s i * (2*d.overMass i + d.excess i)) + 2 * (∑ i ∈ levels, d.s i)
  upper : data.G + data.Mplus ≤ ∑ i ∈ levels, d.s i * (d.cut r (i+1) + 2*d.overMass i)
  exterior : ∀ T', μ.prob T' ≠ 0 → ExteriorPlan c x T'
  score : total data.u Merge.q ≤ ExteriorPlan.meanScore μ exterior
  removal : Pricing.ForestPlan c x data.p

namespace GridPlan
variable {T : Labels n} {d : Grid c x} {μ : TreeDist n y} {hx : x ∈ subtourLP n}
  (P : GridPlan c x T d μ hx r)

/-- Failed deletion attempts force the price floor of the surviving bundles. -/
theorem alternatives (hn : 3 ≤ n) (hc : IsMetric c) (ht : lpCost c y ≤ lpCost c x)
    (hg : 0.0046*d.H ≤ 1.0046 * priceGap c x T)
    (hm : priceGap c x T ≤ 1e-7 * lpCost c x) :
    TourLE c (target * lpCost c x) ∨
    0.936 * lpCost c x ≤ (P.marks.bundles hx).floors := by
  have hL := P.data.hL
  rcases le_total (1e-7 * lpCost c x) (total P.data.u Merge.q) with h | he
  · left
    rw [target_eq,sub_mul]
    exact ExteriorPlan.tour hn hc hx μ ht P.exterior (h.trans P.score)
  rcases le_total (1e-7 * lpCost c x) (∑ i, (P.data.p i).gain) with h | hr
  · left
    rw [target_eq,sub_mul]
    exact TourLE.mono (P.removal.tour hn hc hx) (sub_le_sub_left h _)
  right
  let led : Ledger (lpCost c x) (P.marks.bundles hx).floors :=
    ⟨P.data, by rw [P.gridCost]; exact P.lower.trans (d.lower_budget hx r _),
      by rw [P.gridCost]; exact P.upper.trans (d.upper_budget hx r _)⟩
  have pg : 0.0046*P.data.H ≤ 1.0046 * (lpCost c x - ∑ i, (P.data.u i).mst) := by
    rw [P.gridCost,P.treeCost]
    exact hg
  have mst : lpCost c x - (∑ i, (P.data.u i).mst) ≤ 0.000000100001 * lpCost c x := by
    rw [P.treeCost]
    unfold priceGap at hm
    linarith only [hm,hL]
  have budget : PriceBudget (lpCost c x) (P.marks.bundles hx).floors :=
    ⟨⟨led,pg⟩,mst,show total P.data.u Merge.q ≤ _ by linarith only [he,hL],
      show (∑ i, (P.data.p i).gain) ≤ _ by linarith only [hr,hL]⟩
  exact budget.floor_bound

end GridPlan

/-- Probabilistic input needed only if the marked bundles cover enough cost. -/
structure NearInput (μ : TreeDist n y) (m : Marking c x r) (hx : x ∈ subtourLP n) where
  plans : ↥m.family → Exterior.PairPlan μ x
  routes : ∀ p : Labels n → Shore n → ℝ,
    (∀ T, μ.prob T ≠ 0 → CutPacking c (oddVerts T) (p T)) →
      Nonempty (Assignment (Acceptance.ofPlans (B := m.bundles hx) hx plans) p)

theorem NearInput.tour {μ : TreeDist n y} {m : Marking c x r} {hx : x ∈ subtourLP n}
    (N : NearInput μ m hx) (hn : 3 ≤ n) (hc : IsMetric c) (ht : lpCost c y ≤ lpCost c x)
    (hf : 0.936 * lpCost c x ≤ (m.bundles hx).floors) :
    TourLE c (target * lpCost c x) := by
  have hL : 0 ≤ lpCost c x := sum_nonneg fun e _ => mul_nonneg (hc.nonneg e) (hx.1 e)
  rw [target_eq]
  refine TourLE.mono (near_integral_tour hn hc hx μ ht (m.bundles hx) hf
    (Acceptance.ofPlans hx N.plans) ?_) (by linarith only [hL])
  intro p hp
  obtain ⟨z⟩ := N.routes p hp
  exact ⟨z.toChargeData hc hx hp⟩

/-- Necessary properties of any instance on which the claimed tour might fail. -/
structure Hard (c x : Sym2 (Fin n) → ℝ) : Prop where
  large : 10000000 < n
  positive : 0 < lpCost c x
  costly : ∀ T, IsSpanningTree n T → priceGap c x T < 1e-7 * lpCost c x
  diffuse : (∑ e ∈ edgeFinset n, (c e)^2 * x e) < 1e-7 * (lpCost c x)^2
  connected : ∀ u v, (edgeGraph (low c (1e-7 * lpCost c x))).Reachable u v

theorem hard_or_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    Hard c x ∨ TourLE c (target * lpCost c x) := by
  rw [target_eq]
  by_cases h : n ≤ 10000000
  · exact Or.inr (ten_million hn hc hx h)
  by_cases hs : ∃ T, IsSpanningTree n T ∧ 1e-7 * lpCost c x ≤ priceGap c x T
  · obtain ⟨T,hT,hcheap⟩ := hs
    unfold priceGap at hcheap
    exact Or.inr (cheap_tree hn hc hx hT (by linarith only [hcheap]))
  by_cases hm : 1e-7 * (lpCost c x)^2 ≤ ∑ e ∈ edgeFinset n, (c e)^2 * x e
  · exact Or.inr (moment_target hn hc hx hm)
  by_cases hd : ∃ u v, ¬ (edgeGraph (low c (1e-7 * lpCost c x))).Reachable u v
  · obtain ⟨u,v,hdisc⟩ := hd
    exact Or.inr (tour_of_threshold_disconnect hn hc hx hdisc)
  left
  have hL : 0 ≤ lpCost c x := sum_nonneg fun e _ => mul_nonneg (hc.nonneg e) (hx.1 e)
  have hpos : 0 < lpCost c x := by
    by_contra! hzero
    apply hm
    rw [le_antisymm hzero hL]
    simpa using (show 0 ≤ ∑ e ∈ edgeFinset n, (c e)^2 * x e from
      sum_nonneg fun e _ => mul_nonneg (sq_nonneg _) (hx.1 e))
  exact ⟨lt_of_not_ge h,hpos,fun T hT => lt_of_not_ge (fun hh => hs ⟨T,hT,hh⟩),
    lt_of_not_ge hm,fun u v => by_contra fun huv => hd ⟨u,v,huv⟩⟩

/-- The remaining existence assertion, explicitly separated from the reduction.
It requires actual plans, including their accounting and local probabilities.
No tour or tour-cost comparison occurs among the requested outputs. -/
def Construction : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (c x : Sym2 (Fin n) → ℝ), IsMetric c →
    ∀ hx : x ∈ subtourLP n, Hard c x → ∀ r : RootEdge n, x r.edge = 1 → c r.edge = 0 → Twin x r →
    ∀ T : Labels n, IsKruskal (-c) T → ∀ d : Grid c x,
      0.0046*d.H ≤ 1.0046 * priceGap c x T →
    ∀ μ : TreeDist n (r.restrict x), IsMaxEntropyLimit μ →
    ∃ P : GridPlan c x T d μ hx r.u₀,
      0.936 * lpCost c x ≤ (P.marks.bundles hx).floors → Nonempty (NearInput μ P.marks hx)

/-- The full pointwise conclusion *conditional* on the construction. -/
theorem rounding_of_construction (h : Construction) (hn : 3 ≤ n) (hc : IsMetric c)
    (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (3/2 - 1 / 10^7) * lpCost c x := by
  apply gap_of_twin_gap _ hn hc hx
  intro m hm c' hc' x' hx' r hx₀ hc₀ twins
  rcases hard_or_tour hm hc' hx' with hard | done
  · obtain ⟨T,hT⟩ := exists_isKruskal (by omega : 2 ≤ m) (-c')
    obtain ⟨d,hd⟩ := Grid.exists_good (by omega) hT hc'.nonneg hx'
    obtain ⟨μ,hμ⟩ := exists_maxEntropy_treeDist hx' r hx₀
    obtain ⟨P,near⟩ := h m hm c' x' hc' hx' hard r hx₀ hc₀ twins T hT d hd μ hμ
    have ht := (free_root_cost x' r hc₀).le
    rcases P.alternatives hm hc' ht hd (hard.costly T hT.1).le with done | hf
    · exact done
    obtain ⟨N⟩ := near hf
    exact N.tour hm hc' ht hf
  exact done

/-- The full ratio conclusion *conditional* on the construction. -/
theorem ratio_of_construction (h : Construction) :
    integralityRatio Set.univ ≤ 3 / 2 - 1 / 10 ^ 7 := by
  apply ratio_le (by norm_num)
  intro m _ hm c' hc'
  exact RoundsAt.opt (fun _ hx => rounding_of_construction h hm hc' hx) hm hc' (by norm_num)

end RecursiveTSP
