import RecursiveTSP.CleanRouting
import RecursiveTSP.Assembly

/-!
# Reduction to local clean charges

The reference tree is obtained from the subtour point. Unclean labels,
retention probability, marginal domination and uniformization over all
reference outcomes are handled internally.
-/

noncomputable section
namespace RecursiveTSP
open TSPGap Finset Price Retention

/-- The remaining local classification and tests for clean labels only. -/
def CleanShoreRouting : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ {c x : Sym2 (Fin n) → ℝ}, IsMetric c →
    ∀ {hx : x ∈ subtourLP n}, Hard c x → ∀ {r : RootEdge n} (h₁ : x r.edge = 1)
      (h₀ : c r.edge = 0) (ht : Twin x r) {T : Labels n} {d : Grid c x}
      {μ : TreeDist n (r.restrict x)}, IsMaxEntropyLimit μ →
    ∀ a : GridAccounts c x T d hx r.u₀, 0.936 * lpCost c x ≤ (a.marks.bundles hx).floors →
    ∀ K : ∀ h : ↥a.family, Exterior.BoundaryLaw μ (a.links ht h₁ h₀ h).data,
    ∀ p : Labels n → Shore n → ℝ,
      (∀ T, μ.prob T ≠ 0 → CutPacking c (oddVerts T) (p T)) →
    ∀ ν : TreeDist n (referencePoint r x),
      Nonempty (CleanRouting (a.marks.bundles hx) (a.links ht h₁ h₀) K hx ν p)

theorem shoreRouting_of_clean (h : CleanShoreRouting) : ShoreRouting := by
  intro n hn c x hc hx hard r h₁ h₀ ht T d μ hμ a hf K p hp
  obtain ⟨ν⟩ := reference_exists (by omega : 2 ≤ n) hx h₁
  obtain ⟨q⟩ := h hn hc hard h₁ h₀ ht hμ a hf K p hp ν
  exact ⟨q.toAssignment⟩

theorem ratio_of_clean_parts (block : BlockConstruction) (boundary : BoundaryRepresentation)
    (route : CleanShoreRouting) : integralityRatio Set.univ ≤ 3 / 2 - 1 / 10 ^ 7 :=
  ratio_of_parts block boundary (shoreRouting_of_clean route)

end RecursiveTSP
