import Reservations.CloudAcyclicStrings
import Reservations.PathTodayLiveRank
import Reservations.SoftNextEndpointBudget

/-! # Incidence and the exceptional charge at a terminal

The basis contains every interior link of an intact string and both
its rims. Denote the number of these rims at a terminal by its
retained valence. A terminal of retained valence one on a large live
string may need one extra exceptional referral. Each such string can
supply at most one of these terminals. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K A : Finset (Piece n)} {U V W Z : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace CycleSet
variable (C : q.CycleSet J)

def singlePoles (H : Labels q.final.card) :=
  (q.terminals J).filter fun V =>
    q.valence (q.retainedRims H J) V ≤ 1 ∧
      ∃ A ∈ C.liveStrings H ∩ q.largeStrings H J, V ∈ (q.ends J A).image Prod.snd

theorem single_count (hj : q.relevant J) (h : q.First H J) :
    (C.singlePoles H).card ≤ min (C.liveStrings H).card (q.largeStrings H J).card := by
  choose! f good ends using fun V (hv : V ∈ C.singlePoles H) => (mem_filter.mp hv).2.2
  refine (card_le_card_of_injOn f good ?_).trans
    (le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right))
  intro V hv W hw eq
  by_contra ne
  have large := (mem_inter.mp (good V hv)).2
  have endW : W ∈ (q.ends J (f V)).image Prod.snd := eq.symm ▸ ends W hw
  exact q.sole_string_pair hj h (mem_filter.mp large).1 (ends V hv) endW ne
    (mem_filter.mp hv).2.1 (mem_filter.mp hw).2.1 large

theorem off_string (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (ha : A ∈ q.strings J) (off : ¬ (A ∩ C.interior).Nonempty) :
    A ∈ q.unbroken H J := by
  refine q.unbroken_mem.mpr ⟨ha,fun e he => ?_⟩
  by_contra he'
  have hem : e ∈ C.pool \ H := by
    rw [(C.restriction hj hh).2]
    exact mem_sdiff.mpr ⟨(mem_filter.mp he).1,he'⟩
  obtain ⟨_,i,hi,ha'⟩ := mem_filter.mp he
  obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp hi
  have hin := (q.vertices_of_adj C.in_block (q.adj_of_mem C.in_region (mem_sdiff.mp hem).1)).1
  exact off ⟨q.U i,mem_inter.mpr ⟨ha',mem_inter.mpr ⟨hin,(mem_inter.mp (component_sub ha ha')).2⟩⟩⟩

theorem off_rims (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (tv : V ∈ q.terminals J) (off : V ∉ q.vertices C.pool J) :
    q.linksAt H V ⊆ q.linksAt (q.retainedRims H J) V := by
  intro e he
  obtain ⟨U,uj,vu,eq⟩ := q.linksAt_other (hh.sub.trans inter_subset_right) he
  have uo := (q.basis_touches hh vu).resolve_left (mem_sdiff.mp tv).2
  have ui := mem_inter.mpr ⟨uj,uo⟩
  let A := cluster (core R.graph J) (J ∩ q.ordinary) U
  have ha : A ∈ q.strings J := mem_image_of_mem _ ui
  have ua : U ∈ A := cluster_self _ ui
  have offA : ¬ (A ∩ C.interior).Nonempty := by
    rintro ⟨Y,hy⟩
    have interior := C.whole_string ha (mem_inter.mp hy).1 (mem_inter.mp hy).2 ua
    have adj := q.basis_core hj.1 hh vu.symm
    rw [← C.full interior] at adj
    exact off (q.vertices_of_adj C.in_block (mem_filter.mp adj).2).2
  have intact := C.off_string hj hh ha offA
  obtain ⟨p,_,pr,pe⟩ := q.rim_for_terminal hh ua tv vu.symm
  have same : e = p := Sym2.map.injective q.U_inj (by rw [eq,pe,Sym2.eq_swap])
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨A,intact,same.symm ▸ pr⟩,(mem_filter.mp he).2⟩

theorem live_of_low_rims (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (tv : V ∈ q.terminals J) (low : q.valence (q.retainedRims H J) V ≤ 1)
    (high : 2 ≤ q.valence H V) : V ∈ q.vertices C.pool J := by
  by_contra off
  have le : q.valence H V ≤ q.valence (q.retainedRims H J) V :=
    card_le_card (C.off_rims hj hh tv off)
  omega

include C in
theorem whole_rim_pos (hj : q.relevant J) (h : q.First H J)
    (tv : V ∈ q.terminals J \ q.isolates J) :
    1 ≤ q.valence (q.retainedRims H J) V := by
  obtain ⟨ht,hn⟩ := mem_sdiff.mp tv
  by_cases active : V ∈ q.vertices C.pool J
  · obtain ⟨A,ha,hv⟩ := C.live_at_terminal hj h active ht
    obtain ⟨e,he,_⟩ := q.whole_rim_end hj.1 h.1 (mem_filter.mp ha).1 hv
    exact card_pos.mpr ⟨e,he⟩
  exact (positive_off_isolate hj h.1 (q.terminal_sub J ht) hn).trans
    (card_le_card (C.off_rims hj h.1 ht active))

end CycleSet
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.CycleSet.single_count
#print axioms Reservations.Bands.Region.Schedule.CycleSet.whole_rim_pos
