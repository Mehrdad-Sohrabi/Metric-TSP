import RecursiveTSP.GridBridges

/-!
# Candidate edges in the residual graph

A pair has a chosen orientation. The first cell is its owner for an
assigned pair. Each unassigned pair must be a bridge.
-/
noncomputable section

namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  {q : Schedule R R.children} {Y : Finset (Shore n)}

structure Candidates (q : Schedule R R.children) (Y : Finset (Shore n)) where
  pairs : Finset (Shore n × Shore n)
  live : ∀ p ∈ pairs, p.1 ∈ q.survive ∧ p.2 ∈ q.survive ∧ R.graph.Adj p.1 p.2
  orient : ∀ p ∈ pairs, p.swap ∉ pairs
  assigned : Finset (Shore n × Shore n)
  sub : assigned ⊆ pairs
  ordinary : ∀ p ∈ assigned, p.1 ∈ Y ∧ q.loss p.1 ≤ 0.013 ∧ 0.8 ≤ pairSum x p.1 p.2 ∧
    1 - pairSum x p.1 p.2 ≤
      0.006 + 1.012 * q.loss p.1 + 0.003 * ((cutSum x p.1 - 2) + (cutSum x p.2 - 2))
  double : ∀ U V W, (U,V) ∈ assigned → (U,W) ∈ assigned → V ≠ W → q.neighbors U = {V,W}
  bridges : ∀ i j, (q.U i,q.U j) ∈ pairs → (q.U i,q.U j) ∉ assigned →
    (edgeGraph q.F).IsBridge s(i,j)

namespace Candidates
variable (a : Candidates q Y) {p t : Shore n × Shore n}

theorem unique (hp : p ∈ a.pairs) (ht : t ∈ a.pairs)
    (he : s(p.1,p.2) = s(t.1,t.2)) : p = t := by
  rcases Sym2.eq_iff.mp he with hh | hh
  · exact Prod.ext hh.1 hh.2
  · exact False.elim (a.orient p hp ((show t = p.swap from Prod.ext hh.2.symm hh.1.symm) ▸ ht))

theorem sep (hp : p ∈ a.pairs) : Disjoint p.1 p.2 := by
  obtain ⟨hu,hv,ha⟩ := a.live _ hp
  exact R.children_disjoint (q.survive_sub hu) (q.survive_sub hv) ha.ne

theorem excess_nn (hx : x ∈ subtourLP n) (hp : p ∈ a.pairs) :
    0 ≤ cutSum x p.1 - 2 ∧ 0 ≤ cutSum x p.2 - 2 :=
  ⟨R.child_excess hx (q.survive_sub (a.live _ hp).1),
    R.child_excess hx (q.survive_sub (a.live _ hp).2.1)⟩

end Candidates
end RecursiveTSP.Price.Grid.Region.Schedule
