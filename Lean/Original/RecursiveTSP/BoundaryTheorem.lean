import RecursiveTSP.WeightedTrees
import RecursiveTSP.KernelCondition
import RecursiveTSP.ExteriorProof

/-! The conditional exterior-pair law follows from the spanning-tree
hypotheses alone. No spectral input is required here. -/
noncomputable section
namespace RecursiveTSP
open TSPGap Finset Exterior
variable {n : ℕ} {x y : Sym2 (Fin n) → ℝ}

theorem exterior_projection (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    (W : Shore n) (hw : W.Nonempty) (B : Labels n) :
    HasProjection (avoidDist (connLaw μ W) B) :=
  conditional_closed μ W hw B HasProjection closed_projection (tilted_projection μ hμ)

/-- Unconditional discharge of the boundary representation in the assembly. -/
theorem boundary_representation : BoundaryRepresentation :=
  boundary_of_projection exterior_projection

/-- The exterior test can be made for any matched boundary with the specified
mass bounds, including points on proper faces of the spanning tree polytope. -/
theorem Exterior.Matched.law {μ : TreeDist n y} {r : Fin n} {W : Shore n}
    {L R D : Labels n} {h : Geometry.ExteriorData x r W L R D}
    (M : Matched μ h) (hx : x ∈ subtourLP n) : BoundaryLaw μ h :=
  M.ofDeterminants hx fun S T ht =>
    M.diagonal_of_projection hx S T ht (exterior_projection μ M.entropy W h.nonempty _)

def Link.plan {r : RootEdge n} {h : Labels n} {μ : TreeDist n (r.restrict x)}
    (l : Link x r h) (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ) : PairPlan μ x :=
  ((l.matched hμ).law hx).plan hx

theorem Link.acceptance {r : RootEdge n} {h : Labels n} {μ : TreeDist n (r.restrict x)}
    (l : Link x r h) (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ) :
    μ.expect ((l.plan hx hμ).chance hx) = 0.115 :=
  (l.plan hx hμ).chance_mean hx

end RecursiveTSP
