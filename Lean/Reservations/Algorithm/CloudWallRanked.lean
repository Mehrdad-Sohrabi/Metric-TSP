import Reservations.CloudWallForest

/-! Decide each spoke separately by a strict-prefix connectivity test. -/
noncomputable section
namespace Reservations.Spokes
open Finset Classical SimpleGraph
set_option maxHeartbeats 1700000

theorem along_path {V : Type} {G : SimpleGraph V} {x y : V}
    (path : G.Reachable x y) (P : V → Prop)
    (step : ∀ a b, G.Adj a b → (P a ↔ P b)) : P x ↔ P y := by
  obtain ⟨walk⟩ := path
  induction walk with
  | nil => rfl
  | cons e _ ih => exact (step _ _ e).trans ih

variable {ι κ σ : Type} {part : ι → κ} {site : ι → σ} {A B : Finset ι}
  {p : ι → ℝ ×ₗ (ℕ ×ₗ ℕ)} {i : ι}

theorem along_forest {x y : κ ⊕ σ}
    (path : (forestGraph part site A).Reachable x y) (P : κ ⊕ σ → Prop)
    (step : ∀ a ∈ A, P (.inl (part a)) ↔ P (.inr (site a))) : P x ↔ P y := by
  refine along_path path P ?_
  intro a b edge
  by_cases eq : P a ↔ P b
  · exact eq
  exfalso
  suffices h : forestGraph part site A ≤
      SimpleGraph.fromEdgeSet {e | ∃ u v, e = s(u,v) ∧ (P u ↔ P v)} by
    obtain ⟨⟨u,v,e,hp⟩,_⟩ := (h edge)
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact eq hp
    exact eq hp.symm
  refine Finset.sup_le fun z hz => ?_
  intro u v hv
  obtain ⟨h,ne⟩ := (edge_adj ..).mp hv
  refine ⟨⟨_,_,?_,step z hz⟩,ne⟩
  exact Sym2.eq_iff.mpr h

theorem RankedKruskal.criterion (g : RankedKruskal part site p A B)
    (inj : Set.InjOn p ↑A) (hi : i ∈ A) :
    i ∈ B ↔ ¬ (forestGraph part site (A.filter fun j => p j < p i)).Reachable
      (.inl (part i)) (.inr (site i)) := by
  let H := (forestGraph part site B).deleteEdges
    {s(Sum.inl (part i), Sum.inr (site i))}
  constructor
  · intro ib path
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp g.acyclic (has_link ib))
    refine (along_forest path (H.Reachable (.inl (part i))) ?_).mp Reachable.rfl
    intro j hj
    obtain ⟨jb,lt⟩ := mem_filter.mp hj
    have sub : forestGraph part site (B.filter fun z => p z ≤ p j) ≤ H := by
      intro x y edge
      refine deleteEdges_adj.mpr ⟨forest_mono (filter_subset _ _) edge,?_⟩
      intro eq
      have link : (forestGraph part site (B.filter fun z => p z ≤ p j)).Adj
          (.inl (part i)) (.inr (site i)) := by
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact edge
        exact edge.symm
      obtain ⟨k,hk,pk,sk⟩ := at_end link
      obtain ⟨kb,le⟩ := mem_filter.mp hk
      have keq := g.unique k kb i ib pk (Sum.inr.inj sk).symm
      exact lt.not_ge (keq ▸ le)
    have r := (g.covers j jb).mono sub
    exact ⟨fun h => h.trans r,fun h => h.trans r.symm⟩
  intro no
  by_contra bad
  apply no
  refine (g.covers i hi).mono (forest_mono ?_)
  intro j hj
  obtain ⟨jb,le⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨g.sub jb,le.lt_of_ne fun eq =>
    bad ((inj (g.sub jb) hi eq) ▸ jb)⟩

end Reservations.Spokes
#print axioms Reservations.Spokes.RankedKruskal.criterion
