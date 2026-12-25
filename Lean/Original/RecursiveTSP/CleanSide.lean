import RecursiveTSP.CleanCoin
import RecursiveTSP.CleanParity

/-! The sharpened contribution of the separating bundle to (28).
For a single bundle the two odd payments share a common multiplier. -/
noncomputable section
namespace RecursiveTSP.Link
open TSPGap Finset Exterior
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {G : Labels n}
  {μ : TreeDist n (r.restrict x)} (g : Link x r G) (K : BoundaryLaw μ g.data)
  (hx : x ∈ subtourLP n) {S S' : Shore n}

theorem clean_side_bound (hd : Disjoint S S')
    (he : S ∪ S' = g.A ∨ S ∪ S' = g.B) (hn : S.Nonempty) (hn' : S'.Nonempty)
    (hc : cutSum x S ≤ 2.00025) (hc' : cutSum x S' ≤ 2.00025) (hs : 1/2 ≤ g.side μ S) :
    let w := g.side μ S - 1/2
    μ.expect (fun T => max
      (if Odd (T ∩ cutEdges S).card then beta * (∑ e ∈ G ∩ cutEdges S, x e) *
        g.cleanChance K hx T else 0)
      (if Odd (T ∩ cutEdges S').card then beta * (∑ e ∈ G ∩ cutEdges S', x e) *
        g.cleanChance K hx T else 0)) ≤
    beta * 0.115 * ((∑ e ∈ G ∩ cutEdges S, x e) * Charges.A w + Charges.E w) :=
  g.clean_side_of_tests K hx hd he hs (g.clean_tests K hx hd he hn hn' hc hc')

end RecursiveTSP.Link
