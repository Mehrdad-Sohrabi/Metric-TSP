import RecursiveTSP.BoundaryTheorem
import RecursiveTSP.LocalAccounts
import RecursiveTSP.RoutingReduction

/-!
# Reduction to the two combinatorial constructions

The tree law is proved in BoundaryTheorem. ResidualTheorem supplies the
local decomposition. Main combines the terminal and nonterminal arguments
to obtain the routing and applies this reduction.
-/
noncomputable section
namespace RecursiveTSP
open TSPGap Finset Price

def LocalDecomposition : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (c x : Sym2 (Fin n) → ℝ), IsMetric c →
    ∀ hx : x ∈ subtourLP n, Hard c x → ∀ r : RootEdge n, x r.edge = 1 →
    ∀ h₀ : c r.edge = 0, Twin x r → ∀ T : Labels n, IsKruskal (-c) T →
    ∀ d : Grid c x, 0.0046*d.H ≤ 1.0046 * priceGap c x T →
    ∀ μ : TreeDist n (r.restrict x), ∀ hμ : IsMaxEntropyLimit μ,
      ∃ a : LocalAccounts c x T d r.u₀,
        (∀ R, (a.recd R).q = R.expected hx hμ h₀) ∧
        (∀ R, (a.recd R).A =
          ∑ U ∈ R.candidates, min (pairSum x U R.Pᶜ) 0.013) ∧
        Nonempty (Pricing.ForestPlan c x a.p)

theorem block_of_local (h : LocalDecomposition) : BlockConstruction := by
  intro n hn c x hc hx hard r h₁ h₀ twins T hT d hd μ hμ
  obtain ⟨a,gain,cap,rem⟩ := h n hn c x hc hx hard r h₁ h₀ twins T hT d hd μ hμ
  exact ⟨a.toGridAccounts hc hx hT,fun i => gain (LocalAccounts.idx d i),
    fun i => cap (LocalAccounts.idx d i),rem⟩

theorem rounding_of_local (blocks : LocalDecomposition) (routes : CleanShoreRouting)
    {n : ℕ} (hn : 3 ≤ n) {c x : Sym2 (Fin n) → ℝ} (hc : IsMetric c)
    (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (3/2 - 1 / 10^7) * lpCost c x :=
  rounding_of_construction (construction_of_parts (block_of_local blocks)
    boundary_representation (shoreRouting_of_clean routes)) hn hc hx

theorem ratio_of_local (blocks : LocalDecomposition) (routes : CleanShoreRouting) :
    integralityRatio Set.univ ≤ 3 / 2 - 1 / 10 ^ 7 :=
  ratio_of_clean_parts (block_of_local blocks) boundary_representation routes

end RecursiveTSP
