import RecursiveTSP.PeakOne
import RecursiveTSP.PeakTwo
import RecursiveTSP.PeakExceptional

/-! Inequality (28) when the union separates one or two marked bundles. -/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val} {P S U : Shore n}

theorem hard_peak (s : Terminal d r links S P) (t : Terminal d r links U P)
    (a : Actual d links) (h : P ∩ U = P \ S) (l : PeakLayout links P S U)
    (laws : ∀ j, BoundaryLaw μ (links j).data) :
    ∃ w, Charges.TerminalCases w ∧
      μ.expect (fun T => max (pay links laws a.hx S T) (pay links laws a.hx U T)) ≤
      beta*0.115*w := by
  by_cases he : ∀ j ∈ l.sep, S ∪ U = (links j).A ∨ S ∪ U = (links j).B
  · rcases (show l.sep.card = 1 ∨ l.sep.card = 2 by
      have := card_pos.mpr l.ne; have := l.small; omega) with h₁|h₂
    · obtain ⟨g,hg⟩ := card_eq_one.mp h₁
      have hmem : g ∈ l.sep := by simp [hg]
      have he' := he g hmem
      by_cases hs : 1/2 ≤ (links g).side μ S
      · exact PeakLayout.one laws s t a h l hg he' hs
      have hu := (links g).side_add μ a.hx (opposite_disjoint s t a h).symm (l.cross g hmem)
      rw [union_comm] at he'
      exact PeakLayout.Goal.symm (PeakLayout.one laws t s a (flip h) (l.reverse h)
        hg he' (by linarith only [hs,hu]))
    obtain ⟨g,k,hne,hgk⟩ := card_eq_two.mp h₂
    exact PeakLayout.two laws s t a h l (by simp [hgk] : g ∈ l.sep)
      (by simp [hgk] : k ∈ l.sep) hne he
  push Not at he
  obtain ⟨g,hg,ha,hb⟩ := he
  exact exceptional_peak s t a h l laws g hg (not_or.mpr ⟨ha,hb⟩)

end RecursiveTSP.Classification
