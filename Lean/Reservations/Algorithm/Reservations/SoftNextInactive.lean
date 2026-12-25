import Reservations.SoftNextActive

/-! # Neighbors of an inactive terminal use distinct intact non-circuit strings -/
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
variable {D : Finset (Piece n)}
namespace CycleSet
variable (C : q.CycleSet J)

theorem inactive_string (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (ha : D ∈ q.strings J) (hu : u ∈ D) (hp : p ∈ q.terminals J)
    (up : (core R.graph J).Adj u p) (off : p ∉ q.vertices C.pool J) :
    D ∈ q.unbroken H J \ C.liveStrings H := by
  have hn : ¬ (D ∩ C.interior).Nonempty := by
    rintro ⟨v,hv⟩
    have hi := C.whole_string ha (mem_inter.mp hv).1 (mem_inter.mp hv).2 hu
    have hpu : p ∈ J.filter ((q.indexed C.pool).Adj u) := by
      rw [C.full hi]
      exact mem_usable.mpr ⟨(mem_sdiff.mp hp).1,up⟩
    exact off (q.vertices_of_adj C.in_block (mem_filter.mp hpu).2).2
  refine mem_sdiff.mpr ⟨q.unbroken_mem.mpr ⟨ha,fun e he => ?_⟩,
    fun h => hn (mem_filter.mp h).2⟩
  by_contra he'
  have hem : e ∈ C.pool \ H := by
    rw [(C.restriction hj hh).2]
    exact mem_sdiff.mpr ⟨(mem_filter.mp he).1,he'⟩
  obtain ⟨_,i,hi,ha'⟩ := mem_filter.mp he
  obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp hi
  have hin := (q.vertices_of_adj C.in_block (q.adj_of_mem C.in_region (mem_sdiff.mp hem).1)).1
  exact hn ⟨q.U i,mem_inter.mpr ⟨ha',mem_inter.mpr ⟨hin,(mem_inter.mp (component_sub ha ha')).2⟩⟩⟩

theorem inactive_valence (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (hp : p ∈ q.terminals J) (off : p ∉ q.vertices C.pool J) :
    q.valence H p ≤ (q.unbroken H J \ C.liveStrings H).card := by
  refine (card_le_card (q.linksAt_mono hh.sub p)).trans ?_
  change q.valence (q.heavyPool J) p ≤ _
  rw [q.neighbor_valence (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right)]
  let D := J.filter ((q.indexed (q.heavyPool J)).Adj p)
  let W := cluster (core R.graph J) (J ∩ q.ordinary)
  have f (u) (hu : u ∈ D) := pool_end hj.1 hp (mem_filter.mp hu).2
  have sub : D.image W ⊆ q.unbroken H J \ C.liveStrings H := by
    intro L hL
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hL
    exact C.inactive_string hj hh (mem_image_of_mem _ (f u hu).1)
      (cluster_self _ (f u hu).1) hp (f u hu).2 off
  have inj : Set.InjOn W D := by
    intro v hv u hu eq
    have ha : W u ∈ q.strings J := mem_image_of_mem _ (f u hu).1
    have hm : u ∈ W u := cluster_self _ (f u hu).1
    have hn : v ∈ W u := by rw [←eq]; exact cluster_self _ (f v hv).1
    obtain ⟨r,a⟩ := arm_of_end hj ha hp hm (f u hu).2
    exact a.unique_left hm hn (f u hu).2 (f v hv).2
  simpa only [card_image_of_injOn inj] using card_le_card sub

theorem all_large_or_leaf (hj : q.relevant J) (hh : q.First H J)
    (three : 3 ≤ (q.terminals J).card) (live : (C.liveStrings H).card = 1)
    (few : (q.unbroken H J).card ≤ 2) (hp : p ∈ q.terminals J) :
    3 ≤ (usable R.graph J p).card ∨ q.valence H p ≤ 1 := by
  by_cases hv : p ∈ q.vertices C.pool J
  · exact .inl (mem_filter.mp (C.active_large hj hh three live.le hp hv)).2
  right
  have := C.inactive_valence hj hh.1 hp hv
  have sub : C.liveStrings H ⊆ q.unbroken H J := filter_subset _ _
  have := card_sdiff_add_card_eq_card sub
  omega

end CycleSet
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.CycleSet.all_large_or_leaf
