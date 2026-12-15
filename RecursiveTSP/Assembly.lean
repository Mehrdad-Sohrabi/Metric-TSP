import RecursiveTSP.GridBudget
import RecursiveTSP.Determinantal
import RecursiveTSP.Link

/-!
# Separating the three constructions

The three propositions in this file are hypotheses of the last theorem.
None is declared as an axiom. The first concerns the cell decompositions,
the second the conditional determinantal law, and the third the assignment
of payments to interfaces.
-/

noncomputable section
namespace RecursiveTSP
open TSPGap Finset Price
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {T : Labels n} {r : RootEdge n}
    {hx : x ∈ subtourLP n} {d : Grid c x} {μ : TreeDist n (r.restrict x)}

def GridAccounts.links (a : GridAccounts c x T d hx r.u₀)
    (ht : Twin x r) (h₁ : x r.edge = 1) (h₀ : c r.edge = 0)
    (h : ↥a.family) : Link x r h.val :=
  Classical.choice (by
    obtain ⟨_,_,hs,he⟩ := a.chosen h.val h.property
    exact hs.link he hx ht h₁ h₀)

/-- Structural input in the deletion part of the argument. -/
def BlockConstruction : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (c x : Sym2 (Fin n) → ℝ), IsMetric c →
    ∀ hx : x ∈ subtourLP n, Hard c x → ∀ r : RootEdge n, x r.edge = 1 →
    ∀ h₀ : c r.edge = 0, Twin x r → ∀ T : Labels n, IsKruskal (-c) T →
    ∀ d : Grid c x, 0.0046*d.H ≤ 1.0046 * priceGap c x T →
    ∀ μ : TreeDist n (r.restrict x), ∀ hμ : IsMaxEntropyLimit μ,
      ∃ a : GridAccounts c x T d hx r.u₀,
        (∀ i, (a.data.u i).q = (a.e i).expected hx hμ h₀) ∧
        (∀ i, (a.data.u i).A =
          ∑ U ∈ (a.e i).candidates, min (pairSum x U (a.e i).Pᶜ) 0.013) ∧
        Nonempty (Pricing.ForestPlan c x a.data.p)

open Exterior in
/-- Spectral input. Only the conditional void probabilities on a rectangle
of positive demand need a representation. -/
def BoundaryRepresentation : Prop :=
  ∀ {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {h : Labels n},
    x ∈ subtourLP n → x r.edge = 1 → Twin x r →
    ∀ {μ : TreeDist n (r.restrict x)}, IsMaxEntropyLimit μ →
    ∀ l : Link x r h, ∀ (S : Finset ↥l.data.test.left) (T : Finset ↥l.data.test.right),
      0 < Exterior.target (Matched.demand x S T) →
      Nonempty (DiagonalLaw (avoidDist (connLaw μ (l.U ∪ l.V))
        (omitLabels (l.U ∪ l.V) S T)) (original S ∪ original T))

def plansFor (a : GridAccounts c x T d hx r.u₀)
    (ht : Twin x r) (h₁ : x r.edge = 1) (h₀ : c r.edge = 0)
    (K : ∀ h : ↥a.family, Exterior.BoundaryLaw μ (a.links ht h₁ h₀ h).data) :
    ↥a.family → Exterior.PairPlan μ x :=
  fun h => (K h).plan hx

/-- The reference-tree tests and the terminal assignments for actual grid
links. The dual packings may depend on the sampled tree. -/
def ShoreRouting : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ {c x : Sym2 (Fin n) → ℝ}, IsMetric c →
    ∀ {hx : x ∈ subtourLP n}, Hard c x → ∀ {r : RootEdge n} (h₁ : x r.edge = 1)
      (h₀ : c r.edge = 0) (ht : Twin x r) {T : Labels n} {d : Grid c x}
      {μ : TreeDist n (r.restrict x)}, IsMaxEntropyLimit μ →
    ∀ a : GridAccounts c x T d hx r.u₀, 0.936 * lpCost c x ≤ (a.marks.bundles hx).floors →
    ∀ K : ∀ h : ↥a.family, Exterior.BoundaryLaw μ (a.links ht h₁ h₀ h).data,
    ∀ p : Labels n → Shore n → ℝ,
      (∀ T, μ.prob T ≠ 0 → CutPacking c (oddVerts T) (p T)) →
      Nonempty (Assignment (Acceptance.ofPlans (B := a.marks.bundles hx) hx
        (plansFor a ht h₁ h₀ K)) p)

theorem construction_of_parts (block : BlockConstruction) (boundary : BoundaryRepresentation)
    (route : ShoreRouting) : Construction := by
  intro n hn c x hc hx hard r h₁ h₀ ht T hT d hd μ hμ
  obtain ⟨a,gain,cap,⟨rem⟩⟩ := block n hn c x hc hx hard r h₁ h₀ ht T hT d hd μ hμ
  refine ⟨a.assemble hc hT hμ h₀ gain cap rem, fun hf => ?_⟩
  have K (h : ↥a.family) : Exterior.BoundaryLaw μ (a.links ht h₁ h₀ h).data :=
    ((a.links ht h₁ h₀ h).matched hμ).ofDeterminants hx (boundary hx h₁ ht hμ _)
  exact ⟨⟨plansFor a ht h₁ h₀ K,route hn hc hard h₁ h₀ ht hμ a hf K⟩⟩

theorem ratio_of_parts (block : BlockConstruction) (boundary : BoundaryRepresentation)
    (route : ShoreRouting) : integralityRatio Set.univ ≤ 3 / 2 - 1 / 10 ^ 7 :=
  ratio_of_construction (construction_of_parts block boundary route)

end RecursiveTSP
