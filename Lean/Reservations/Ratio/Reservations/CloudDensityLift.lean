import Reservations.CloudDensityPool
import Reservations.CloudKruskalRims

/-! # Lifting subsets of the suppressed edges

A solid subgraph which meets a string contains its two boundary
edges. Thus its surviving strings inject into the chosen set S.
Pruning can only improve the uncharged part of the cut. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V : Piece n}
  {H T S : Labels q.final.card} {e : Label q.final.card}
  {C : q.CutPool J}
namespace RimSelection
variable (L : q.RimSelection J T)

theorem pick_active (hj : q.relevant J) (ha : A ∈ q.strings J)
    (hu : U ∈ A) (hi : U ∈ C.interior) : L.pick A ∈ C.pool := by
  obtain ⟨i,j,eq,he⟩ := q.rim_orientation hj.1 ha (L.mem A ha)
  obtain ⟨hi',hj',huv⟩ := directed_mem.mp he
  have h : q.U j ∈ J.filter ((q.indexed C.pool).Adj (q.U i)) := by
    rw [C.full (C.whole_string ha hu hi hi')]
    exact mem_usable.mpr ⟨(mem_sdiff.mp hj').1,huv⟩
  rw [eq]
  exact (edgeGraph_adj.mp (q.indexed_adj.mp (mem_filter.mp h).2)).1

theorem pick_selected (hj : q.relevant J) (hs : C.pool ⊆ L.base ∪ S)
    (ha : A ∈ q.strings J) (hu : U ∈ A) (hi : U ∈ C.interior) : L.pick A ∈ S := by
  have h := hs (L.pick_active hj ha hu hi)
  exact (mem_union.mp h).resolve_left fun b => (mem_sdiff.mp b).2 (L.pick_mem ha)

theorem interior_selected (hj : q.relevant J) (hs : C.pool ⊆ L.base ∪ S) :
    C.interior ⊆ S.biUnion L.string := by
  intro U hu
  let A := cluster (core R.graph J) (J ∩ q.ordinary) U
  have ha : A ∈ q.strings J := mem_image_of_mem _ (C.in_subset hu)
  have hU : U ∈ A := cluster_self _ (C.in_subset hu)
  exact mem_biUnion.mpr ⟨L.pick A,L.pick_selected hj hs ha hU hu,by rwa [L.string_pick hj ha]⟩

theorem rim_selected (hj : q.relevant J) (hs : C.pool ⊆ L.base ∪ S) :
    C.pool \ q.insideLinks J ⊆ S.biUnion (fun e => q.rimLinks J (L.string e)) := by
  intro e he
  obtain ⟨he,hni⟩ := mem_sdiff.mp he
  have hp := C.sub he
  obtain ⟨_,i,j,rfl,ho,_⟩ := mem_filter.mp (mem_inter.mp hp).1
  have hU := (q.vertices_of_adj C.in_block (q.adj_of_mem C.in_region he)).1
  have h : q.U i ∈ C.interior := mem_inter.mpr ⟨hU,ho⟩
  obtain ⟨p,hp',ha⟩ := mem_biUnion.mp (L.interior_selected hj hs h)
  exact mem_biUnion.mpr ⟨p,hp',mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨hp,i,Sym2.mem_mk_left _ _,ha⟩,hni⟩⟩

theorem hit_bound (hj : q.relevant J) (hs : C.pool ⊆ L.base ∪ S) (he : S ⊆ L.E) :
    C.hits ≤ 2*S.card := by
  rw [C.rim_hits (mem_filter.mp hj.1).1]
  refine (card_le_card (L.rim_selected hj hs)).trans (card_biUnion_le.trans ?_)
  have h := sum_le_sum (s:=S) fun e h => q.rim_count hj (L.string_mem hj (he h))
  simpa only [sum_const,smul_eq_mul,mul_comm] using h

theorem base_card (hj : q.relevant J) : L.base.card = (J ∩ q.ordinary).card := by
  have he : L.E.card = (q.strings J).card := card_image_of_injOn (L.pick_inj hj)
  have h := card_sdiff_add_card_eq_card L.E_sub
  rw [q.pool_count hj,he] at h
  exact Nat.add_right_cancel h

theorem pool_eq (hj : q.relevant J) (ha : (edgeGraph L.base).IsAcyclic) :
    (L.E.card:ℝ) - rank L.base L.E = q.cycles J := by
  have hf' : L.base ⊆ TSPGap.edgeFinset q.final.card :=
    (sdiff_subset.trans inter_subset_right).trans ((q.block_sub _).trans q.F_sub)
  have hc := card_add_numComp_of_isAcyclic hf' ha
  have he : L.E.card = (q.strings J).card := card_image_of_injOn (L.pick_inj hj)
  obtain ⟨F,hF⟩ := q.first_basis J
  have hp := q.cycles_eq hj hF.1
  have hb := card_add_numComp_of_isAcyclic
    ((hF.1.sub.trans inter_subset_right).trans ((q.block_sub J).trans q.F_sub)) hF.1.acyclic
  rw [numComp_eq_of_reachable_eq hF.1.reach] at hb
  rw [rank,L.base_union,sub_eq_iff_eq_add,← add_sub_assoc,eq_sub_iff_add_eq]
  rw [q.pool_count hj] at hp
  rw [L.base_card hj] at hc
  exact_mod_cast (by omega :
    L.E.card + numComp (q.heavyPool J) = q.cycles J + numComp L.base)

theorem selected_pool (hj : q.relevant J) (ha : (edgeGraph L.base).IsAcyclic)
    (he : S ⊆ L.E) : ∃ C : q.CutPool J, C.pool ⊆ L.base ∪ S ∧
      2*(1-(Column.f:ℝ))*S.card - 2*rank L.base S ≤ C.pressure := by
  have hsub : L.base ∪ S ⊆ q.heavyPool J := union_subset sdiff_subset (he.trans L.E_sub)
  obtain ⟨C,hC,hp⟩ := q.prune hj hsub
  refine ⟨C,hC,?_⟩
  have ht : (C.hits:ℝ) ≤ 2*S.card := by exact_mod_cast L.hit_bound hj hC he
  have hf' : L.base ⊆ TSPGap.edgeFinset q.final.card :=
    (sdiff_subset.trans inter_subset_right).trans ((q.block_sub _).trans q.F_sub)
  have hc : (L.base.card:ℝ) + numComp L.base = q.final.card := by
    exact_mod_cast card_add_numComp_of_isAcyclic hf' ha
  have hf : 0 ≤ (Column.f:ℝ) := le_of_lt (by exact_mod_cast Paths.Price.parameters.1)
  rw [card_union_of_disjoint (L.base_disjoint.mono_right he),Nat.cast_add] at hp
  rw [rank,C.nullity_price (mem_filter.mp hj.1).1]
  linarith only [hc,hp,mul_le_mul_of_nonneg_left ht hf]

end RimSelection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.RimSelection.selected_pool
