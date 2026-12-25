import Reservations.Merger

/-!
# A finite induction principle on the integer price grid

For a fixed finite instance, below some integer level all Kruskal
edges in a cell are free. The induction only needs a step at a genuine
merger. In particular it has no lower bound assumption on positive costs.
-/
noncomputable section
namespace Reservations.Bands
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {K : Labels n} {U : Piece n}

theorem zero_level (d : Bands c x) (hc : IsMetric c) (K : Labels n) :
    ∃ j : ℤ, ∀ e ∈ K ∩ d.F j, c e = 0 := by
  by_cases hp : (K.filter (fun e => 0 < c e)).Nonempty
  · obtain ⟨e,he,low⟩ := exists_min_image _ c hp
    refine ⟨d.index e,fun a ha => le_antisymm (le_of_not_gt ?_) (hc.nonneg _)⟩
    intro h
    obtain ⟨ha,hl⟩ := mem_inter.mp ha
    exact (mem_filter.mp hl).2.not_ge ((d.index_spec e (mem_filter.mp he).2).1.trans
      (low a (mem_filter.mpr ⟨ha,h⟩)))
  exact ⟨0,fun a ha => le_antisymm (le_of_not_gt fun h => hp
    ⟨a,mem_filter.mpr ⟨(mem_inter.mp ha).1,h⟩⟩) (hc.nonneg _)⟩

theorem by_regions (d : Bands c x) (hc : IsMetric c) (K : Labels n)
    (P : Piece n → Prop)
    (free : ∀ i U, d.Cell i U → (∀ e ∈ K ∩ d.F i, c e = 0) → P U)
    (step : ∀ R : d.Region, (∀ A ∈ R.children, P A) → P R.P) :
    ∀ i U, d.Cell i U → P U := by
  obtain ⟨k,hk⟩ := d.zero_level hc K
  have increase (j : ℤ) (prev : ∀ U, d.Cell j U → P U) :
      ∀ U, d.Cell (j+1) U → P U := by
    intro U hU
    by_cases same : d.Cell j U
    · exact prev U same
    obtain ⟨a,ha⟩ := hU.nonempty
    let V := compVerts ((edgeGraph (d.F j)).connectedComponentMk a)
    have hv : d.Cell j V := ⟨_,rfl⟩
    have hv' : a ∈ V := mem_compVerts.mpr rfl
    have sub := hv.mono hU (show j ≤ j+1 by omega) hv' ha
    let R : d.Region := ⟨j,U,hU,⟨V,hv,sub,fun bad => same (Subset.antisymm sub bad ▸ hv)⟩⟩
    exact step R fun A h => prev A (R.mem_children.mp h).1
  intro i
  by_cases hi : i ≤ k
  · exact fun U h => free i U h fun e he => hk e (inter_subset_inter Subset.rfl (d.F_mono hi) he)
  have h : ∀ t : ℕ, ∀ U, d.Cell (k+t) U → P U := by
    intro t
    induction t with
    | zero => simpa only [Nat.cast_zero,add_zero] using (fun U h => free k U h hk)
    | succ t ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact increase _ ih
  have eq : k + ((i-k).toNat : ℤ) = i := by omega
  exact eq ▸ h (i-k).toNat

theorem top_cell (d : Bands c x) (hn : 1 ≤ n) : ∃ i, d.Cell i univ := by
  let v : Fin n := ⟨0,hn⟩
  obtain ⟨e,_,hm⟩ := exists_max_image (univ : Labels n) c ⟨s(v,v),mem_univ _⟩
  obtain ⟨i,_,hi⟩ := d.exists_interval (max 1 (c e)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨i+1,(edgeGraph (d.F (i+1))).connectedComponentMk v,?_⟩
  ext w
  rw [mem_compVerts,SimpleGraph.ConnectedComponent.eq]
  refine iff_of_true (mem_univ _) ?_
  by_cases hv : w = v
  · rw [hv]
  exact (edgeGraph_adj.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp hv⟩,
      ((hm s(w,v) (mem_univ _)).trans (le_max_right _ _)).trans_lt hi⟩,hv⟩).reachable

theorem free_merger {I : Type} {pool : I → Labels n} {i : ℤ}
    (hK : IsKruskal (-c) K) (hU : d.Cell i U)
    (zero : ∀ e ∈ K ∩ d.F i, c e = 0)
    (slot : ∀ e ∈ K, c e = 0 → ∃ j, pool j = {e}) : Grid.Merger pool U := by
  have hr : (edgeGraph (K ∩ d.F i)).Reachable = (edgeGraph (d.F i)).Reachable :=
    low_reach hK _
  have he : U.biUnion (fun v => {v}) = U := by ext; simp
  rw [← he]
  apply Grid.Merger.grow (edgeGraph (K ∩ d.F i)) U (fun v => {v}) hU.nonempty
  · intro a ha b hb
    rw [hr]
    exact hU.reach ha hb
  · intro a ha b hab
    exact hU.absorb ha ((edgeGraph_mono inter_subset_right hab).reachable)
  · intro a _ b _ ne
    simp [ne]
  · exact fun a _ => .point a
  intro a _ b _ hab
  have hm := (edgeGraph_adj.mp hab).1
  obtain ⟨j,hj⟩ := slot _ (mem_inter.mp hm).1 (zero _ hm)
  refine ⟨j,?_⟩
  rw [hj,singleton_subset_iff]
  exact mem_betweenEdges_pair.mpr (.inl ⟨mem_singleton_self _,mem_singleton_self _⟩)

end Reservations.Bands
