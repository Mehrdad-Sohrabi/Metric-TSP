import RecursiveTSP.Kernel
import RecursiveTSP.ProjectionLaw
import RecursiveTSP.Assembly

/-! Conditioning preserves the projection law up to a normalizing factor.
The estimate for positive demand ensures that this factor is exactly one.
Restriction and diagonalization give the boundary representation. -/

noncomputable section
namespace RecursiveTSP
open TSPGap Finset Exterior

namespace Exterior.Matched

theorem diagonal_of_projection {n : ℕ} {x y : Sym2 (Fin n) → ℝ}
    {μ : TreeDist n y} {r : Fin n} {W : Finset (Fin n)} {L R D : Labels n}
    {h : Geometry.ExteriorData x r W L R D}
    (M : Matched μ h) (hx : x ∈ subtourLP n)
    (S : Finset ↥(L \ D)) (T : Finset ↥(R \ D)) (ht : 0 < target (demand x S T))
    (hp : HasProjection (avoidDist (connLaw μ W) (omitLabels W S T))) :
    Nonempty (DiagonalLaw (avoidDist (connLaw μ W) (omitLabels W S T))
      (original S ∪ original T)) := by
  have hn := M.normalized hx
  have hr : FixedRankWeight (n-1) (connLaw μ W) :=
    fun G hG => Classical.byContradiction fun he => hG (hn.supported G he)
  have hu : totalMass (avoidDist (connLaw μ W) (omitLabels W S T)) = 1 :=
    (fixedRankNormalized_avoidDist hr hn.nonneg (M.avoiding_positive hx S T ht)).total
  obtain ⟨P,hP,h₂,hv⟩ := hp
  simp only [hu,one_mul] at hv
  exact (Kernel.of_projection _ _ P hP h₂ hv).diagonalize (cannot_miss μ h _)

end Exterior.Matched

theorem boundary_of_projection
    (hp : ∀ {n : ℕ} {y : Sym2 (Fin n) → ℝ} (μ : TreeDist n y),
      IsMaxEntropyLimit μ → ∀ W : Shore n, W.Nonempty → ∀ B : Labels n,
        HasProjection (avoidDist (connLaw μ W) B)) : BoundaryRepresentation := by
  intro n x r h hx _ _ μ hμ l S T ht
  exact (l.matched hμ).diagonal_of_projection hx S T ht
    (hp μ hμ _ l.data.nonempty _)

end RecursiveTSP
