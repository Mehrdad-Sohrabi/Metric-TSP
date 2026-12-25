import Reservations.SoftNextLastFour

/-!
# Small terminals stay off any circuit meeting at most two terminals

If a degree-two terminal belongs to the solid core, both of its usable neighbors
also belong. Removing the other terminal of the circuit would disconnect it.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}

namespace CycleSet
variable (C : q.CycleSet J)

theorem active_neighbours (hj : q.relevant J) (hv : v ∈ q.vertices C.pool J)
    (small : (usable R.graph J v).card = 2) (hu : u ∈ usable R.graph J v) :
    u ∈ q.vertices C.pool J := by
  obtain ⟨_,w,i,j,rfl,rfl,e⟩ := mem_filter.mp hv
  have ew := q.indexed_adj.mpr e
  obtain ⟨z,_,ez,ne,_⟩ := q.avoid_label C.in_block C.solid (edgeGraph_adj.mp e).1
  have eq := eq_of_subset_of_card_le (insert_subset
    (q.indexed_pool_core hj.1 (q.indexed_mono C.sub ez)) (singleton_subset_iff.mpr
    (q.indexed_pool_core hj.1 (q.indexed_mono C.sub ew)))) (by rw [small,card_pair ne])
  rw [←eq,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact (q.vertices_of_adj C.in_block ez).2
  exact (q.vertices_of_adj C.in_block ew).2

theorem active_large (hj : q.relevant J) (h : q.First H J)
    (three : 3 ≤ (q.terminals J).card) (few : (C.liveStrings H).card ≤ 1)
    (hp : p ∈ q.terminals J) (hv : p ∈ q.vertices C.pool J) : p ∈ q.largeEnds J := by
  let D := q.vertices C.pool J ∩ q.terminals J
  have cap : D.card ≤ 2 := (C.live_two hj h).trans (by omega)
  have pd : p ∈ D := mem_inter.mpr ⟨hv,hp⟩
  have rem : (D.erase p).card ≤ 1 := by rw [card_erase_of_mem pd]; omega
  obtain ⟨r,hr,other⟩ : ∃ r ∈ (q.terminals J).erase p, ∀ w ∈ D.erase p, w = r := by
    by_cases he : (D.erase p).Nonempty
    · obtain ⟨r,hr⟩ := he
      exact ⟨r,mem_erase.mpr ⟨(mem_erase.mp hr).1,(mem_inter.mp (mem_erase.mp hr).2).2⟩,
        fun _ hw => card_le_one.mp rem _ hw _ hr⟩
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < ((q.terminals J).erase p).card by
      rw [card_erase_of_mem hp];omega)
    exact ⟨r,hr,fun w hw => (he ⟨w,hw⟩).elim⟩
  have rp := (mem_erase.mp hr).1
  have rj := (mem_sdiff.mp (mem_erase.mp hr).2).1
  by_contra no
  have small := largeEnd_degree hj.1 (mem_sdiff.mp hp).1 no
  have sub : q.terminals J ⊆ insert r D := by
    intro y hy
    by_cases yr : y = r
    · exact mem_insert.mpr (.inl yr)
    have ey := (mem_filter.mp hj.1).2.core_biconnected.erase r rj p
      (mem_erase.mpr ⟨rp.symm,(mem_sdiff.mp hp).1⟩) y (mem_erase.mpr ⟨yr,(mem_sdiff.mp hy).1⟩)
    refine mem_insert.mpr (.inr (mem_inter.mpr ⟨?_,hy⟩))
    refine propagate_reachable ey (fun z => z ∈ q.vertices C.pool J) hv ?_
    intro i j hi edge
    obtain ⟨ir,ij⟩ := mem_erase.mp edge.2.1
    have sm : (usable R.graph J i).card = 2 := by
      by_cases io : i ∈ q.ordinary
      · exact q.ordinary_degree (mem_filter.mp hj.1).1 ij io
      have ip : i = p := by_contra fun n => ir (other _ (mem_erase.mpr
        ⟨n,mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨ij,io⟩⟩⟩))
      rw [ip,small]
    exact C.active_neighbours hj hi sm (mem_usable.mpr ⟨(mem_erase.mp edge.2.2).2,edge.1⟩)
  have outside (u) (hu : u ∈ D) (ne : u ≠ p) : u = r :=
    other _ (mem_erase.mpr ⟨ne,hu⟩)
  have few' : q.terminals J ⊆ ({r,p} : Finset _) := by
    intro u hu
    rw [mem_insert,mem_singleton]
    rcases mem_insert.mp (sub hu) with e|e
    · exact .inl e
    by_cases ep : u = p
    · exact .inr ep
    exact .inl (outside _ e ep)
  have := card_le_card few'
  rw [card_pair rp] at this
  omega

end CycleSet
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.CycleSet.active_large
