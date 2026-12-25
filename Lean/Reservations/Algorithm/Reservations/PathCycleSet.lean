import Reservations.PathNullity

/-! # A basis for the retained cycles in each complex block -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

structure CycleSet (q : Schedule R R.children) (J : Finset (Piece n)) where
  pool : Labels q.final.card
  tree : Labels q.final.card
  basis : Forest tree pool
  enabled : ¬q.relevant J → pool = ∅
  sub : pool ⊆ q.heavyPool J
  solid : q.Solid pool
  captures : q.relevant J → q.cycles J + tree.card ≤ pool.card

def circuit (J : Finset (Piece n)) : q.CycleSet J := by
  by_cases hh : q.relevant J
  · have hf : q.heavyPool J ⊆ q.blockEdges J := inter_subset_right
    have h := q.reduce_pool hf
    let B := h.choose
    obtain ⟨hs,ha,he⟩ := h.choose_spec
    have ok : B ⊆ TSPGap.edgeFinset q.final.card :=
      (hs.trans hf).trans ((q.block_sub _).trans q.F_sub)
    have p := extend ok (empty_subset _) (by rw [edgeGraph_empty]; exact isAcyclic_bot)
    let E := p.choose
    have hp : Forest E B := p.choose_spec.1
    refine ⟨B,E,hp,fun hn => (hn hh).elim,hs,ha,?_⟩
    intro _
    have hc := card_add_numComp_of_isAcyclic (hp.sub.trans ok) hp.acyclic
    rw [numComp_eq_of_reachable_eq hp.reach] at hc
    change (q.heavyPool J).card + numComp (q.heavyPool J) ≤ B.card + numComp B at he
    have := card_le_card hp.sub
    rw [cycles]
    omega
  exact ⟨∅,∅,⟨Subset.rfl,by rw [edgeGraph_empty]; exact isAcyclic_bot,rfl⟩,fun _ => rfl,
    empty_subset _,fun _ he => (notMem_empty _ he).elim,fun h => (hh h).elim⟩

namespace CycleSet
variable {q} (C : q.CycleSet J)

def interior := q.vertices C.pool J ∩ q.ordinary
def hits := ∑ U ∈ q.terminals J, q.valence C.pool U
def pressure := (1-Incidence.paperPolicy.f)*C.hits + 2*(C.interior.card:ℝ) - 2*C.tree.card

theorem in_block : C.pool ⊆ q.blockEdges J := C.sub.trans inter_subset_right
theorem in_region : C.pool ⊆ q.F := C.in_block.trans (q.block_sub J)
theorem tree_sub : C.tree ⊆ q.blockEdges J := C.basis.sub.trans C.in_block
theorem in_subset : C.interior ⊆ J ∩ q.ordinary :=
  inter_subset_inter (filter_subset _ _) Subset.rfl

theorem nonempty (he : C.pool.Nonempty) : q.relevant J := by
  by_contra hn
  exact he.ne_empty (C.enabled hn)

theorem full (hu : U ∈ C.interior) :
    J.filter ((q.indexed C.pool).Adj U) = usable R.graph J U := by
  obtain ⟨hv,ho⟩ := mem_inter.mp hu
  obtain ⟨_,V,he⟩ := mem_filter.mp hv
  obtain ⟨i,j,hi,hj,ha⟩ := he
  have ne : C.pool.Nonempty := ⟨_,(edgeGraph_adj.mp ha).1⟩
  exact q.exposed_full (C.nonempty ne).1 C.sub C.solid ⟨i,j,hi,hj,ha⟩ ho

theorem inside_valence (hj : J ∈ q.blocks.blocks) :
    (∑ U ∈ J ∩ q.ordinary, q.valence C.pool U) = 2*C.interior.card := by
  have h : (∑ U ∈ C.interior, q.valence C.pool U) =
      ∑ U ∈ J ∩ q.ordinary, q.valence C.pool U := by
    refine sum_subset C.in_subset fun U hu hn => ?_
    rw [q.neighbor_valence C.in_block,card_eq_zero]
    refine eq_empty_iff_forall_notMem.mpr fun V hv => ?_
    exact hn (mem_inter.mpr ⟨mem_filter.mpr
      ⟨(mem_inter.mp hu).1,V,(mem_filter.mp hv).2⟩,(mem_inter.mp hu).2⟩)
  rw [← h]
  have eq : ∀ U ∈ C.interior, q.valence C.pool U = 2 := by
    intro U hu
    rw [q.neighbor_valence C.in_block,C.full hu]
    exact q.ordinary_degree hj (mem_inter.mp (C.in_subset hu)).1 (mem_inter.mp hu).2
  rw [sum_congr rfl eq,sum_const,smul_eq_mul,mul_comm]

theorem hits_eq (hj : J ∈ q.blocks.blocks) :
    C.hits + 2*C.interior.card = 2*C.pool.card := by
  rw [hits,← C.inside_valence hj,terminals,add_comm, sum_inter_add_sum_sdiff]
  exact q.valence_sum C.in_block

theorem no_hits (hn : ¬q.relevant J) : C.pressure = 0 := by
  have he := C.enabled hn
  have ht := subset_empty.mp (he ▸ C.basis.sub)
  have hi : C.interior = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun U hu => ?_
    obtain ⟨_,_,i,j,_,_,ha⟩ := mem_filter.mp (mem_inter.mp hu).1
    exact notMem_empty _ (he ▸ (edgeGraph_adj.mp ha).1)
  simp [pressure,hits,hi,he,ht,valence,linksAt]

end CycleSet

end Reservations.Bands.Region.Schedule
