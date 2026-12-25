import Reservations.PathCycleSet
import Reservations.PathTodayBoundary

/-! # A basis for any selected part of a block, including proper subsets -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

structure CutPool (q : Schedule R R.children) (J : Finset (Piece n)) where
  pool : Labels q.final.card
  tree : Labels q.final.card
  basis : Forest tree pool
  enabled : ¬q.relevant J → pool = ∅
  sub : pool ⊆ q.heavyPool J
  solid : q.Solid pool

namespace CutPool
variable {A : Finset (Piece n)}
variable {q} (C : q.CutPool J)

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

theorem whole_string (ha : A ∈ q.strings J) (hu : U ∈ A) (hin : U ∈ C.interior) :
    A ⊆ C.interior := by
  intro V hv
  refine propagate_reachable (component_connected ha U hu V hv) (· ∈ C.interior) hin ?_
  intro X Y hX he
  obtain ⟨hj,ho⟩ := mem_inter.mp (component_sub ha he.2.2)
  have hh : Y ∈ J.filter ((q.indexed C.pool).Adj X) := by
    rw [C.full hX]
    exact mem_usable.mpr ⟨hj,he.1⟩
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨hj,X,(mem_filter.mp hh).2.symm⟩,ho⟩


theorem rim_hits (hj : J ∈ q.blocks.blocks) :
    C.hits = (C.pool \ q.insideLinks J).card := by
  have h := q.pool_incidence C.sub
  rw [C.inside_valence hj] at h
  have h' := C.hits_eq hj
  have hc := card_sdiff_add_card_inter C.pool (q.insideLinks J)
  omega

theorem nullity_price (hj : J ∈ q.blocks.blocks) :
    C.pressure = 2*((C.pool.card:ℝ)-C.tree.card) - (Column.f:ℝ)*C.hits := by
  have h := congrArg (fun k : ℕ => (k:ℝ)) (C.hits_eq hj)
  push_cast at h
  rw [pressure]
  change (1-(Column.f:ℝ))*C.hits + _ - _ = _
  linarith only [h]

end CutPool

/-- Prune bridges only after picking the strings. -/
theorem prune (hj : q.relevant J) (hs : H ⊆ q.heavyPool J) :
    ∃ C : q.CutPool J, C.pool ⊆ H ∧
      (H.card:ℝ) + numComp H - q.final.card ≤ (C.pool.card:ℝ) - C.tree.card := by
  obtain ⟨B,hsub,hsolid,h⟩ := q.reduce_pool (hs.trans inter_subset_right)
  have hb := hsub.trans hs
  have hf : B ⊆ TSPGap.edgeFinset q.final.card :=
    (hb.trans inter_subset_right).trans ((q.block_sub _).trans q.F_sub)
  obtain ⟨F,hF,_⟩ := extend hf (empty_subset _) (by rw [edgeGraph_empty]; exact isAcyclic_bot)
  refine ⟨⟨B,F,hF,fun hn => False.elim (hn hj),hb,hsolid⟩,hsub,?_⟩
  change (H.card:ℝ) + numComp H - q.final.card ≤ (B.card:ℝ) - F.card
  have h' : (H.card:ℝ) + numComp H ≤ (B.card:ℝ) + numComp B := by exact_mod_cast h
  linarith only [h',hF.count hf]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.prune
