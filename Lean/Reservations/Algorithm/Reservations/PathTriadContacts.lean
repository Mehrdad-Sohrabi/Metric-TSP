import Reservations.PathTriadIntact

/-!
# Every untested edge is incident to one of the two poles
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z S : Piece n}
  {H T F : Labels q.final.card} {B : q.BlockTrees}

namespace Triad
variable (g : q.Triad J)
include g

theorem sole (hm : 2 ≤ (q.strings J).card) (hu : U ∈ J ∩ q.ordinary)
    (hv : V ∈ q.terminals J) (hz : Z ∈ q.terminals J)
    (he : usable R.graph J U = {V,Z}) :
    q.neighbors U = usable R.graph J U := by
  have hj := g.rel.1
  have hb := (mem_filter.mp hj).1
  refine Subset.antisymm ?_ (q.usable_neighbors (q.blocks.sub _ hb) _)
  intro X hx
  have hx' := q.witness_neighbors hb (mem_inter.mp hu).1 (mem_inter.mp hu).2 hx
  by_contra hn
  have hsub (Y) (hy : Y ∈ usable R.graph J U) : Y ∈ (J.erase U).erase X := by
    obtain ⟨h₁,h₂,_⟩ := mem_usable.mp hy
    exact mem_erase.mpr ⟨fun eq => hn (eq ▸ hy),mem_erase.mpr ⟨h₂.ne.symm,h₁⟩⟩
  have hv' : V ∈ usable R.graph J U := by rw [he];simp
  have hz' : Z ∈ usable R.graph J U := by rw [he];simp
  apply chord_separates (mem_filter.mp hj).2 (mem_inter.mp hu).1 he hx'
    (q.neighbors_mem hx).2 hn
  exact g.reach hm (mem_inter.mp hu).2 (pole_of_link hv hu (mem_usable.mp hv').2)
    (pole_of_link hz hu (mem_usable.mp hz').2) (hsub V hv') (hsub Z hz')

theorem within (h : Forest H (q.heavyPool J)) (ha : A ∈ q.strings J) (hu : U ∈ A)
    (hv : V ∈ A) : (remaining (q.indexed H) J).Reachable U V := by
  refine propagate_reachable (component_connected ha _ hu _ hv)
    (fun V => (remaining (q.indexed H) J).Reachable U V) (.refl _) ?_
  intro X Y hr he
  obtain ⟨hx,ho⟩ := mem_inter.mp (component_sub ha he.2.1)
  exact hr.trans (q.basis_join h g.rel.1 hx ho
    (mem_usable.mpr ⟨(mem_inter.mp (component_sub ha he.2.2)).1,he.1⟩))

theorem reachable (hm : 2 ≤ (q.strings J).card) (h : Forest H (q.heavyPool J))
    (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ q.neighbors U) :
    (remaining (q.indexed H) J).Reachable U V := by
  let A := cluster (core R.graph J) (J ∩ q.ordinary) U
  have ha : A ∈ q.strings J := mem_image_of_mem _ hu
  have hU : U ∈ A := cluster_self _ hu
  rcases mem_union.mp (g.confined hm ha hU hv) with hV|hV
  · exact g.within h ha hU hV
  obtain ⟨X,hx,he⟩ := g.hits ha hV
  obtain ⟨hx',ho⟩ := mem_inter.mp (component_sub ha hx)
  exact (g.within h ha hU hx).trans (q.basis_join h g.rel.1 hx' ho
    (mem_usable.mpr ⟨(mem_sdiff.mp (pole_is_terminal hV)).1,he⟩))

theorem equal_contact (hm : 2 ≤ (q.strings J).card) (hh : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (hu : U ∈ J ∩ q.ordinary) :
    q.valence T U ≤ q.valence H U := by
  rw [q.neighbor_valence t.sub,q.neighbor_valence (hh.sub.trans inter_subset_right)]
  refine card_le_card fun V hv => ?_
  obtain ⟨hV,ha⟩ := mem_filter.mp hv
  have hg := q.indexed_le (t.sub.trans (q.block_sub _)) ha
  have hJ := q.blocks.sub J (mem_filter.mp g.rel.1).1
  have hr := g.reachable hm hh hu (mem_filter.mpr ⟨hJ hV,hg⟩)
  obtain ⟨i,j,rfl,rfl,ha⟩ := ha
  have h₁ : (edgeGraph H).Reachable i j :=
    q.indexed_reach.mpr (hr.mono (remaining_mono _ hJ))
  have he : s(i,j) ∈ H := by
    by_contra hn
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp t.acyclic ha)
    refine h₁.mono ?_
    intro a b h
    refine deleteEdges_adj.mpr ⟨edgeGraph_mono hk h,?_⟩
    intro ht'
    exact hn ((Set.mem_singleton_iff.mp ht') ▸ (edgeGraph_adj.mp h).1)
  exact mem_filter.mpr ⟨hV,q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨he,ha.ne⟩)⟩

theorem no_inner (hm : 2 ≤ (q.strings J).card) (hh : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (q.innerMiss H T J).card = 0 := by
  refine Nat.eq_zero_of_le_zero ((inner_le_flags g.rel.1 hh t hk).trans ?_)
  refine le_of_eq (sum_eq_zero fun U hu => ?_)
  rw [flags,ite_eq_right (fun h => (not_lt_of_ge (g.equal_contact hm hh t hk hu))
    (h.2.resolve_left (not_not.mpr (mem_inter.mp hu).2))),card_empty]

theorem failed_bound (hm : 2 ≤ (q.strings J).card) (hh : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (H \ q.trialEdges T J).card ≤ q.cycles J + 2 := by
  have he := dense_exact g.rel hh t hk
  rw [g.three,g.one,g.components hh.1,g.no_inner hm hh.1 t hk] at he
  have h : H \ q.trialEdges T J ⊆ q.denseEdges H T J :=
    fun _ hc => mem_filter.mpr ⟨(mem_sdiff.mp hc).1,.inr (mem_sdiff.mp hc).2⟩
  exact (card_le_card h).trans (by omega)

end Triad

theorem tree_fixed_of_pool {e : Label q.final.card} (hh : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (he : e ∈ T) (hf : e ∈ q.heavyPool J) : e ∈ H := by
  induction e using Sym2.ind with
  | _ i j =>
    have hn : i ≠ j := (q.pool_ends hf).1
    have hr : (edgeGraph H).Reachable i j := by
      rw [hh.reach]
      exact (edgeGraph_adj.mpr ⟨hf,hn⟩).reachable
    by_contra h
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp t.acyclic
      (edgeGraph_adj.mpr ⟨he,hn⟩))
    refine hr.mono ?_
    intro a b ha
    refine deleteEdges_adj.mpr ⟨edgeGraph_mono hk ha,?_⟩
    intro ht'
    exact h ((Set.mem_singleton_iff.mp ht') ▸ (edgeGraph_adj.mp ha).1)

end Reservations.Bands.Region.Schedule
