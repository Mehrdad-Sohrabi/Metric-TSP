import RecursiveTSP.HardPeak
import RecursiveTSP.Separating
import RecursiveTSP.TerminalTheorem

/-! The terminal estimate corresponding to (28) and the simultaneous assignment of charges. -/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Exterior

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val}

theorem peak_control (a : Actual d links) (laws : ∀ j, BoundaryLaw μ (links j).data) :
    PeakControl d links laws a.hx := by
  intro P S U s t h
  rcases le_or_gt ((∑ e ∈ active links S, x e) + ∑ e ∈ active links U, x e) 1.0135 with hh|hh
  · exact easy_peak s t a hh laws
  obtain ⟨l⟩ := (show Contest d links P S U from ⟨a,s,t,h,hh⟩).layout
  exact hard_peak s t a h l laws

theorem terminals (a : Actual d links) (laws : ∀ j, BoundaryLaw μ (links j).data)
    (ν : TreeDist n (referencePoint r x)) : Nonempty (TerminalRouting d links laws a.hx ν) :=
  terminal_routing a (peak_control a laws) ν

end RecursiveTSP.Classification
