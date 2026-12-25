import Reservations.SoftNextThree

/-! # The valence at a terminal is bounded by the number of strings -/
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

theorem pool_end (hj : J ∈ q.cyclic) (hp : p ∈ q.terminals J)
    (e : (q.indexed (q.heavyPool J)).Adj p u) :
    u ∈ J ∩ q.ordinary ∧ (core R.graph J).Adj u p := by
  have ho : u ∈ q.ordinary := by
    obtain ⟨i,j,rfl,rfl,h⟩ := e
    obtain ⟨_,a,b,he,ho,_⟩ := mem_filter.mp (mem_inter.mp (edgeGraph_adj.mp h).1).1
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ((mem_sdiff.mp hp).2 ho).elim
    exact ho
  obtain ⟨uj,edge⟩ := mem_usable.mp (q.indexed_pool_core hj e)
  exact ⟨mem_inter.mpr ⟨uj,ho⟩,(show (core R.graph J).Adj p u from edge).symm⟩

theorem terminal_valence_bound (hj : q.relevant J) (hp : p ∈ q.terminals J) :
    q.valence (q.heavyPool J) p ≤ (q.strings J).card := by
  rw [q.neighbor_valence (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right)]
  let D := J.filter ((q.indexed (q.heavyPool J)).Adj p)
  let C := cluster (core R.graph J) (J ∩ q.ordinary)
  have f (u) (hu : u ∈ D) := pool_end hj.1 hp (mem_filter.mp hu).2
  have sub : D.image C ⊆ q.strings J := image_subset_image (fun u hu => (f u hu).1)
  have inj : Set.InjOn C D := by
    intro v hv u hu eq
    have ha : C u ∈ q.strings J := mem_image_of_mem _ (f u hu).1
    have hm : u ∈ C u := cluster_self _ (f u hu).1
    have hn : v ∈ C u := by rw [←eq]; exact cluster_self _ (f v hv).1
    obtain ⟨r,a⟩ := arm_of_end hj ha hp hm (f u hu).2
    exact a.unique_left hm hn (f u hu).2 (f v hv).2
  simpa only [card_image_of_injOn inj] using card_le_card sub

theorem small_valence_bound (hj : J ∈ q.cyclic) (hp : p ∈ q.terminals J)
    (small : p ∉ q.largeEnds J) (ht : r ∈ q.terminals J)
    (e : (core R.graph J).Adj r p) :
    q.valence (q.heavyPool J) p ≤ 1 := by
  rw [q.neighbor_valence (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right)]
  have sub : J.filter ((q.indexed (q.heavyPool J)).Adj p) ⊆ (usable R.graph J p).erase r :=
    fun _ h => mem_erase.mpr ⟨fun eq => (mem_sdiff.mp ht).2
      (eq ▸ (mem_inter.mp (pool_end hj hp (mem_filter.mp h).2).1).2),
      q.indexed_pool_core hj (mem_filter.mp h).2⟩
  have er : r ∈ usable R.graph J p := mem_usable.mpr ⟨(mem_sdiff.mp ht).1,e.symm⟩
  simpa only [card_erase_of_mem er,largeEnd_degree hj (mem_sdiff.mp hp).1 small] using
    card_le_card sub

theorem isolated_valence_zero (hj : J ∈ q.cyclic) (hp : p ∈ q.isolates J) :
    q.valence (q.heavyPool J) p = 0 := by
  rw [q.neighbor_valence (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right),
    card_eq_zero,eq_empty_iff_forall_notMem]
  exact fun v hv => q.isolated_out hj Subset.rfl
    (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hp).1).1,v,(mem_filter.mp hv).2⟩) hp

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.terminal_valence_bound
#print axioms Reservations.Bands.Region.Schedule.small_valence_bound
