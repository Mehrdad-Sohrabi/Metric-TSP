import Reservations.PathContactFamilies

/-!
# An ordinary failure can occur only on a bridge string
A cycle through an ordinary vertex confines every neighbour to its
heavy component. A tree extending the heavy basis can add no edge
there. Consequently the two ordinary ends of a surviving edge pass
the local test.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3100000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V : Piece n}
  {H T D : Labels q.final.card} {e : Label q.final.card} {S : q.PriceSeed} {B : q.BlockTrees}

theorem cycle_support (h : H ⊆ q.F) (he : e ∈ H) (hb : ¬ (edgeGraph H).IsBridge e) :
    ∃ D ⊆ H, q.Solid D ∧ e ∈ D := by
  have hs : e ∈ (edgeGraph H).edgeSet := by
    induction e using Sym2.ind with
    | _ i j => exact edgeGraph_adj.mpr ⟨he,fun h' => (q.mem_F.mp (h he)).ne (congrArg q.U h')⟩
  rw [isBridge_iff_forall_cycle_notMem hs] at hb
  push Not at hb
  obtain ⟨u,p,hp,hm⟩ := hb
  let D := p.edges.toFinset
  have sub : D ⊆ H := by
    intro a ha
    have h₀ := p.edges_subset_edgeSet (show a ∈ p.edges from List.mem_toFinset.mp ha)
    induction a using Sym2.ind
    exact (edgeGraph_adj.mp h₀).1
  refine ⟨D,sub,?_,List.mem_toFinset.mpr hm⟩
  intro a ha hh
  have lift : ∀ a ∈ p.edges, a ∈ (edgeGraph D).edgeSet := by
    intro b hb
    have h₀ := p.edges_subset_edgeSet hb
    have hd : b ∈ D := List.mem_toFinset.mpr hb
    induction b using Sym2.ind
    exact edgeGraph_adj.mpr ⟨hd,(edgeGraph_adj.mp h₀).2⟩
  have hl : (p.transfer (edgeGraph D) lift).IsCycle := hp.transfer _
  apply hh.notMem_edges_of_isCycle hl
  rw [Walk.edges_transfer]
  exact List.mem_toFinset.mp ha

theorem no_new_contact (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (hs : D ⊆ q.heavyPool J) (hd : q.Solid D) (hu : U ∈ q.vertices D J)
    (ho : U ∈ q.ordinary) :
    q.valence T U ≤ q.valence H U := by
  rw [q.neighbor_valence ht.sub,q.neighbor_valence (hh.sub.trans inter_subset_right)]
  refine card_le_card fun V hv => ?_
  obtain ⟨hV,ha⟩ := mem_filter.mp hv
  have hg := q.indexed_le (ht.sub.trans (q.block_sub _)) ha
  have hJ := q.blocks.sub J (mem_filter.mp hj).1
  have hr := q.path_inside hj hs hd hu ho (mem_filter.mpr ⟨hJ hV,hg⟩)
  obtain ⟨i,j,rfl,rfl,ha⟩ := ha
  have h₁ : (edgeGraph H).Reachable i j := by
    rw [hh.reach]
    apply q.indexed_reach.mpr
    refine hr.mono ?_
    intro _ _ he
    exact ⟨q.indexed_mono hs he.1,hJ he.2.1,hJ he.2.2⟩
  have he : s(i,j) ∈ H := by
    by_contra hn
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.acyclic ha)
    refine h₁.mono ?_
    intro a b h
    refine deleteEdges_adj.mpr ⟨edgeGraph_mono hk h,?_⟩
    intro ht'
    exact hn ((Set.mem_singleton_iff.mp ht') ▸ (edgeGraph_adj.mp h).1)
  exact mem_filter.mpr ⟨hV,q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨he,ha.ne⟩)⟩

def innerBridges (q : Schedule R R.children) (J : Finset (Piece n)) :=
  (q.insideLinks J).filter fun e => (edgeGraph (q.heavyPool J)).IsBridge e

theorem inner_bridges (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    q.innerMiss H T J ⊆ q.innerBridges J := by
  intro e he
  obtain ⟨he,hf⟩ := mem_sdiff.mp he
  obtain ⟨he,hi⟩ := mem_inter.mp he
  refine mem_filter.mpr ⟨hi,?_⟩
  by_contra hn
  obtain ⟨D,hs,hd,heD⟩ := cycle_support (q:=q)
    (inter_subset_right.trans (q.block_sub J)) (hh.sub he) hn
  obtain ⟨U,hu,hg⟩ := mem_biUnion.mp (q.missed_flags hj hh ht hk (mem_sdiff.mpr ⟨he,hf⟩))
  rw [flags] at hg
  split at hg
  next hp =>
    have h₁ := (mem_filter.mp hg).2
    have h₂ := (mem_filter.mp hi).2
    have h₃ := q.self_support (hs.trans inter_subset_right) heD
    have h : U ∈ q.vertices D J ∧ U ∈ q.ordinary := by
      induction e using Sym2.ind with
      | _ i j =>
        change U ∈ s(q.U i,q.U j) at h₁
        rcases Sym2.mem_iff.mp h₁ with rfl|rfl
        · exact ⟨(q.block_mem.mp h₃).2.1,h₂ i (Sym2.mem_mk_left i j)⟩
        exact ⟨(q.block_mem.mp h₃).2.2,h₂ j (Sym2.mem_mk_right i j)⟩
    exact (not_lt_of_ge (no_new_contact hj hh ht hk hs hd h.1 h.2))
      (hp.2.resolve_left (not_not.mpr h.2))
  exact notMem_empty _ hg

theorem PriceRun.inner_le_bridges (P : PriceRun S B) (A : RegionalDirections B P.tree)
    (hj : J ∈ q.cyclic) : P.innerFailures J ≤ (q.innerBridges J).card := by
  have hb := (mem_filter.mp hj).1
  exact card_le_card (inner_bridges hj (B.basis _ hb) (q.portion_forest A.tree hb)
    (B.fixed_on A.extendsFixed hb))

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.inner_le_bridges
