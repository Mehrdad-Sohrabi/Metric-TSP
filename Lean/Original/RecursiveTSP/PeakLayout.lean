import RecursiveTSP.TerminalPair

/-! The geometric inputs of the last three cases of (28). -/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {B : Bundles c x}

structure PeakLayout (links : ∀ h : ↥B.family, Link x r h.val) (P S U : Shore n) where
  sep : Finset ↥B.family
  ne : sep.Nonempty
  small : sep.card ≤ 2
  cross : ∀ g ∈ sep, g.val ⊆ cutEdges (S ∪ U)
  touch : ∀ g ∈ sep, (P ⊆ (links g).A ∧ (links g).A ⊆ S ∪ U) ∨
    (P ⊆ (links g).B ∧ (links g).B ⊆ S ∪ U)
  live : ∀ g ∈ sep, g.val ∩ cutEdges S ⊆ active links S ∧ g.val ∩ cutEdges U ⊆ active links U
  above : ∀ g ∈ sep, ∀ k : ↥B.family, k ∉ sep →
    ((k.val ∩ active links S).Nonempty ∨ (k.val ∩ active links U).Nonempty) →
    ((links g).A ∪ (links g).B ⊆ (links k).A ∨ (links g).A ∪ (links g).B ⊆ (links k).B) ∨
    k.val ∩ (active links S ∪ active links U) ⊆ betweenEdges U S \ interface P S

end RecursiveTSP.Classification
