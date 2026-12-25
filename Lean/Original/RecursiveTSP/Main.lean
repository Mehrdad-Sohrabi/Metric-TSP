import RecursiveTSP.ResidualTheorem
import RecursiveTSP.PeakControl
import RecursiveTSP.Nonterminal

/-!
# Integrality ratio of the metric TSP subtour polytope

We first combine the two payment constructions for clean labels. Applying
the grid and boundary results then gives the tour inequality at every
feasible LP point. Taking infima and a supremum gives the ratio theorem.
-/

noncomputable section
namespace RecursiveTSP
open TSPGap Finset Price Retention Exterior Classification

theorem clean_shore_routing : CleanShoreRouting := by
  intro n hn c x hc hx hard r h₁ h₀ ht T d μ hμ a hf K p hp ν
  let B := a.marks.bundles hx
  let links : ∀ h : ↥B.family, Link x r h.val := a.links ht h₁ h₀
  have actual : Actual d links := ⟨hx,h₁,h₀,a.links_selected ht h₁ h₀⟩
  obtain ⟨g⟩ := terminals actual K ν
  obtain ⟨q⟩ := partner_routing actual K hμ ν
  exact ⟨q.combine g hμ h₀ p hp⟩

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ}

/-- Every feasible point, with arbitrary real costs and arbitrary size. -/
theorem metric_tsp_tour_bound (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (3/2 - 1 / 10^7) * lpCost c x :=
  rounding_of_local local_decomposition clean_shore_routing hn hc hx

/-- The same statement with the metric, LP conditions and objectives written out. -/
theorem subtour_polytope_rounding (hn : 3 ≤ n)
    (hc : ∀ e, 0 ≤ c e)
    (htri : ∀ u v w : Fin n, c s(u,w) ≤ c s(u,v) + c s(v,w))
    (hx : ∀ e, 0 ≤ x e)
    (hdeg : ∀ v : Fin n, (∑ e ∈ cutEdges {v}, x e) = 2)
    (hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 2 ≤ ∑ e ∈ cutEdges S, x e) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ (w.edges.map c).sum ≤
        (3/2 - 1 / 10^7) * ∑ e ∈ edgeFinset n, c e * x e :=
  metric_tsp_tour_bound hn ⟨hc,htri⟩ ⟨hx,hdeg,hcut⟩

/-- Multiplicative inequality, also when the LP optimum is zero. -/
theorem metric_tsp_opt_bound (hn : 3 ≤ n) (hc : IsMetric c) :
    tourOpt c ≤ (3/2 - 1 / 10^7) * lpOpt c :=
  RoundsAt.opt (fun _ hx => metric_tsp_tour_bound hn hc hx) hn hc (by norm_num)

/-- The pointwise quotient for every positive denominator. -/
theorem metric_tsp_ratio_bound (hn : 3 ≤ n) (hc : IsMetric c) (hpos : 0 < lpOpt c) :
    tourOpt c / lpOpt c ≤ 3/2 - 1 / 10^7 :=
  (div_le_iff₀ hpos).mpr (metric_tsp_opt_bound hn hc)

/-- The supremum of the integrality ratios over all finite metric instances. -/
theorem subtour_integrality_ratio :
    integralityRatio Set.univ ≤ 3/2 - 1 / 10^7 :=
  ratio_le (by norm_num) (fun _ _ hn _ hc => metric_tsp_opt_bound hn hc)

end RecursiveTSP
