import RecursiveTSP.Twins
import RecursiveTSP.GridHierarchy
import RecursiveTSP.BoundaryLaw

/-! Link the extremal shores of true grid pairs to the conditional boundary law. -/
noncomputable section
namespace RecursiveTSP
open TSPGap Finset

variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {h : Labels n} {d : Price.Grid c x} {i : ℤ} {A B : Shore n}

structure Link (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) (h : Labels n) where
  A : Shore n
  B : Shore n
  U : Shore n
  V : Shore n
  label : h = betweenEdges A B
  marked : Geometry.Marked x r.u₀ A B
  left : Geometry.Extremal x r.u₀ A B U
  right : Geometry.Extremal x r.u₀ B A V
  sep : Disjoint U V
  avoid : AvoidsRootEdge r (U ∪ V)
  data : Geometry.ExteriorData x r.u₀ (U ∪ V) (Geometry.side U V)
    (Geometry.side V U) (Geometry.exclusions x A B U V)

theorem Link.matched (l : Link x r h) {μ : TreeDist n (r.restrict x)}
    (hμ : IsMaxEntropyLimit μ) : Exterior.Matched μ l.data := by
  refine ⟨hμ,?_,?_⟩
  · intro e he
    apply Function.update_of_ne
    rintro rfl
    exact l.avoid.1 ((mem_internalEdges.mp he).2 r.u₀ (by simp [RootEdge.edge]))
  · intro e he
    apply Function.update_of_ne
    rintro rfl
    exact r.edge_notMem_cutEdges l.avoid he

theorem Price.Grid.Cell.avoids (h : d.Cell i A) (hr : r.u₀ ∉ A)
    (hc₀ : c r.edge = 0) : r.v₀ ∉ A := by
  intro hv
  have he : r.edge ∈ edgeFinset n :=
    mem_filter.mpr ⟨mem_univ _, mt Sym2.mk_isDiag_iff.mp r.ne⟩
  have ha : (edgeGraph (d.F i)).Adj r.u₀ r.v₀ :=
    edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨he,hc₀.trans_lt (d.positive _)⟩,r.ne⟩
  exact hr (h.absorb hv ha.symm.reachable)

theorem Price.Grid.Selected.link (hs : d.Selected r.u₀ i A B) (he : h = betweenEdges A B)
    (hx : x ∈ subtourLP n) (ht : Twin x r) (h₁ : x r.edge = 1) (hc₀ : c r.edge = 0) :
    Nonempty (Link x r h) := by
  obtain ⟨U,V,hu,hv,hd,hext⟩ := Geometry.exists_exterior_data hx hs.cuts
  have ha := hs.left.avoids hs.cuts.root₁ hc₀
  have hb := hs.right.avoids hs.cuts.root₂ hc₀
  exact ⟨⟨A,B,U,V,he,hs.cuts,hu,hv,hd,(ht.avoids hx h₁ hs.cuts ha hb hu).union
    (ht.avoids hx h₁ hs.cuts.flip hb ha hv),hext⟩⟩

end RecursiveTSP
