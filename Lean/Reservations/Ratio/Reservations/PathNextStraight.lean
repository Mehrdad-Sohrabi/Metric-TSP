import Reservations.PathNextSupport

/-!
# §6.7. The heavy path with arbitrary interior misses

All vertices except isolated terminals span one heavy path. Every
ordinary vertex has both of its usable edges on that path.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

structure Straight (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) : Prop where
  g : q.TwoPoles J
  single : (q.strings J).card = 1
  base : Forest H (q.heavyPool J)
  tree : Forest T (q.blockEdges J)
  keeps : H ⊆ T

namespace Straight
variable (b : q.Straight H T J)
include b

theorem zero : q.cycles J = 0 := by
  have := b.g.rank
  have := b.single
  omega

theorem ordinary_string : J ∩ q.ordinary ∈ q.strings J := by
  obtain ⟨A,ha⟩ := card_eq_one.mp b.single
  have he : (q.strings J).biUnion id = J ∩ q.ordinary := clusters_biUnion ..
  rw [ha,singleton_biUnion] at he
  rw [← he]
  exact ha.symm ▸ mem_singleton_self _

theorem full_basis : H = q.heavyPool J := by
  have h := q.cycles_eq b.g.rel b.base
  rw [b.zero,zero_add] at h
  exact eq_of_subset_of_card_le b.base.sub h.ge

theorem unique_end (hy : (Y,U) ∈ q.ends J (J ∩ q.ordinary))
    (hz : (Z,U) ∈ q.ends J (J ∩ q.ordinary)) : Y = Z := by
  obtain ⟨p,r,ne,he⟩ := q.string_ends b.g.rel.1 (q.relevant_two b.g.rel) b.ordinary_string
  rw [he,mem_insert,mem_singleton] at hy hz
  rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact congrArg Prod.fst (hy.trans hz.symm)
  · exact (ne ((show p.2 = U from (congrArg Prod.snd hy).symm).trans (congrArg Prod.snd hz))).elim
  · exact (ne ((show p.2 = U from (congrArg Prod.snd hz).symm).trans (congrArg Prod.snd hy))).elim
  exact congrArg Prod.fst (hy.trans hz.symm)

theorem heavy_connected (hu : U ∈ J ∩ q.ordinary) (hx : X ∈ J) (hne : X ∉ q.isolates J) :
    (remaining (q.indexed H) J).Reachable U X := by
  have ha := b.ordinary_string
  by_cases ho : X ∈ q.ordinary
  · exact b.g.within b.base ha hu (mem_inter.mpr ⟨hx,ho⟩)
  have ht : X ∈ q.twoTerminals J := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,ho⟩,hne⟩
  obtain ⟨Y,hy,h₀⟩ := b.g.hits ha ht
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
  exact (b.g.within b.base ha hu hy).trans
    (q.basis_join b.base b.g.rel.1 h₁ h₂ (mem_usable.mpr ⟨hx,h₀⟩))


theorem leaf (hu : U ∈ J ∩ q.ordinary) (hx : X ∈ q.terminals J)
    (ha : (q.indexed H).Adj U X) : Residual.LeafAt (q.indexed H) J X U := by
  intro V hv he
  have ho := (q.basis_touches b.base he).resolve_left (mem_sdiff.mp hx).2
  exact b.unique_end (directed_mem.mpr ⟨mem_inter.mpr ⟨hv,ho⟩,hx,
    (mem_usable.mp (q.basis_core b.g.rel.1 b.base he.symm)).2⟩)
    (directed_mem.mpr ⟨hu,hx,(mem_usable.mp (q.basis_core b.g.rel.1 b.base ha)).2⟩)

theorem full (hu : U ∈ J ∩ q.ordinary) : Residual.FullAt R.graph (q.indexed H) J U := by
  obtain ⟨hu,ho⟩ := mem_inter.mp hu
  refine ⟨hu,q.ordinary_degree (mem_filter.mp b.g.rel.1).1 hu ho,fun V hv => ⟨?_,?_⟩⟩
  · exact q.basis_core b.g.rel.1 b.base
  rw [b.full_basis]
  exact q.ordinary_link b.g.rel.1 hu ho

theorem no_extra (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ J) (h : V ∉ q.isolates J) (he : (q.indexed T).Adj U V) :
    (q.indexed H).Adj U V := by
  have hr := b.heavy_connected hu hv h
  have hJ := q.blocks.sub J (mem_filter.mp b.g.rel.1).1
  obtain ⟨i,j,rfl,rfl,ha⟩ := he
  have h₁ : (edgeGraph H).Reachable i j :=
    q.indexed_reach.mpr (hr.mono (remaining_mono _ hJ))
  have he : s(i,j) ∈ H := by
    by_contra hn
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp b.tree.acyclic ha)
    refine h₁.mono ?_
    intro x y h
    refine deleteEdges_adj.mpr ⟨edgeGraph_mono b.keeps h,?_⟩
    intro ht'
    exact hn ((Set.mem_singleton_iff.mp ht') ▸ (edgeGraph_adj.mp h).1)
  exact q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨he,ha.ne⟩)


theorem le : q.indexed H ≤ R.graph :=
  q.indexed_le ((b.base.sub.trans inter_subset_right).trans (q.block_sub _))

theorem other (hu : U ∈ J ∩ q.ordinary) (he : (q.indexed H).Adj U X) :
    ∃ Y, Interior R.graph (q.indexed H) J U X Y ∧ (q.indexed H).Adj U Y :=
  (b.full hu).has_other (q.indexed_forest b.base.acyclic)
    (mem_usable.mp (q.basis_core b.g.rel.1 b.base he)).1 he

end Straight
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Straight.other
