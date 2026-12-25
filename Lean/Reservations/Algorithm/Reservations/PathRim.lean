import Reservations.PathPeel

/-! # Confinement on the part left by deleting bridges -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

open Exposure

def vertices (H : Labels q.final.card) (J : Finset (Piece n)) :=
  J.filter fun U => ∃ V, (q.indexed H).Adj U V

theorem vertices_of_adj (hs : H ⊆ q.blockEdges J) (he : (q.indexed H).Adj U V) :
    U ∈ q.vertices H J ∧ V ∈ q.vertices H J := by
  have h := q.indexed_local hs he
  exact ⟨mem_filter.mpr ⟨h.1,_,he⟩,mem_filter.mpr ⟨h.2,_,he.symm⟩⟩

theorem self_support (hs : H ⊆ q.blockEdges J) : H ⊆ q.blockEdges (q.vertices H J) := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have h := hs.trans (q.block_sub _)
    exact q.block_mem.mpr ⟨h he,q.vertices_of_adj hs (q.adj_of_mem h he)⟩

theorem isolated_out (hj : J ∈ q.cyclic) (hs : H ⊆ q.heavyPool J)
    (hu : U ∈ q.vertices H J) : U ∉ q.isolates J := by
  intro hi
  obtain ⟨_,V,hv⟩ := mem_filter.mp hu
  have ht := (mem_sdiff.mp (mem_filter.mp hi).1).2
  have ho : V ∈ q.ordinary := by
    obtain ⟨i,j,rfl,rfl,h⟩ := hv
    have h' := (mem_inter.mp (hs (edgeGraph_adj.mp h).1)).1
    obtain ⟨_,a,b,he,ho,_⟩ := mem_filter.mp h'
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (ht ho).elim
    exact ho
  exact disjoint_left.mp (mem_filter.mp hi).2 (q.indexed_pool_core hj (q.indexed_mono hs hv)) ho

theorem path_inside (hj : J ∈ q.cyclic) (hs : H ⊆ q.heavyPool J) (hh : q.Solid H)
    (hu : U ∈ q.vertices H J) (ho : U ∈ q.ordinary)
    (hk : K ∈ q.neighbors U) : (remaining (q.indexed H) J).Reachable U K := by
  obtain ⟨hu,V,hv⟩ := mem_filter.mp hu
  obtain ⟨W,hW,_,_,hr⟩ := q.exposed_side hj hs hh hv ho
  have sub : H ⊆ q.F := (hs.trans inter_subset_right).trans (q.block_sub J)
  have hv' := (q.indexed_local (hs.trans inter_subset_right) hv).2
  have hK := q.witness_neighbors (mem_filter.mp hj).1 hu ho hk
  have adj := (q.neighbors_mem hk).2
  by_contra hn
  have no : K ∉ usable R.graph J U := by
    intro h
    have he := mem_filter.mp ((q.exposed_full hj hs hh hv ho).symm ▸ h :
      K ∈ J.filter ((q.indexed H).Adj U))
    exact hn (SimpleGraph.Adj.reachable (G := remaining (q.indexed H) J) ⟨he.2,hu,hK⟩)
  apply chord_separates (mem_filter.mp hj).2 hu hW hK adj no
  let M := remaining R.graph ((J.erase U).erase K)
  have hv₁ : (remaining (q.indexed H) J).Reachable U V :=
    SimpleGraph.Adj.reachable ⟨hv,hu,hv'⟩
  refine (propagate_reachable hr (fun w => (remaining (q.indexed H) J).Reachable U w ∧
    M.Reachable V w) ⟨hv₁,.refl _⟩ ?_).2
  intro a b ha he
  have h : (remaining (q.indexed H) J).Adj a b :=
    ⟨he.1,(mem_erase.mp he.2.1).2,(mem_erase.mp he.2.2).2⟩
  have hb := ha.1.trans h.reachable
  have ha' : a ≠ K := fun he => hn (he ▸ ha.1)
  have hb' : b ≠ K := fun he => hn (he ▸ hb)
  have hm : M.Adj a b :=
    ⟨q.indexed_le sub he.1,mem_erase.mpr ⟨ha',he.2.1⟩,mem_erase.mpr ⟨hb',he.2.2⟩⟩
  exact ⟨hb,ha.2.trans hm.reachable⟩

theorem solid_meets (hj : J ∈ q.cyclic) (hs : H ⊆ q.heavyPool J) (hh : q.Solid H)
    (hne : H.Nonempty) (ht : (q.terminals J).Nonempty) :
    (q.vertices H J ∩ q.terminals J).Nonempty := by
  by_contra hn
  have hv : (q.vertices H J).Nonempty := by
    obtain ⟨e,he⟩ := hne
    induction e using Sym2.ind with
    | _ i j =>
      have sub := hs.trans inter_subset_right
      exact ⟨_,(q.vertices_of_adj sub (q.adj_of_mem (sub.trans (q.block_sub _)) he)).1⟩
  have hsub : q.vertices H J ⊂ J := by
    refine ⟨filter_subset _ _,fun h => ?_⟩
    obtain ⟨v,hv⟩ := ht
    exact hn ⟨v,mem_inter.mpr ⟨h (mem_sdiff.mp hv).1,hv⟩⟩
  obtain ⟨U,hu,V,hv,he,hout⟩ :=
    cross_of_connected (mem_filter.mp hj).2.core_biconnected.connected hsub hv
  have ho : U ∈ q.ordinary :=
    by_contra fun h => hn ⟨_,mem_inter.mpr ⟨hu,mem_sdiff.mpr ⟨hsub.1 hu,h⟩⟩⟩
  obtain ⟨_,W,hw⟩ := mem_filter.mp hu
  have h := mem_filter.mp (show V ∈ J.filter ((q.indexed H).Adj U) by
    rw [q.exposed_full hj hs hh hw ho]
    exact mem_usable.mpr ⟨hv,he⟩)
  exact hout (mem_filter.mpr ⟨hv,_,h.2.symm⟩)

end Reservations.Bands.Region.Schedule
