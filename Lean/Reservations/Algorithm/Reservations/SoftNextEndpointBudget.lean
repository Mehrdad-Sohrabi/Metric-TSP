import Reservations.SoftNextFrame

/-! # Each completion incidence at a terminal is charged, including repeated ones -/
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

theorem positive_off_isolate (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (hu : u ∈ J) (ni : u ∉ q.isolates J) : 1 ≤ q.valence H u := by
  let K := cluster (q.indexed H) J u
  have hc := cluster_is_heavy hj.1 hh hu ni
  have two := (q.heavy_class_two hj hh hc).trans
    (card_le_card (show K ∩ q.terminals J ⊆ K from inter_subset_left))
  have sub : ({u} : Finset _) ⊂ K :=
    ⟨singleton_subset_iff.mpr (cluster_self _ hu),fun h => by
      have := two.trans (card_le_card h)
      rw [card_singleton] at this
      omega⟩
  obtain ⟨v,hv,w,hw,E,_⟩ := cross_of_connected
    (component_connected (mem_selected.mp hc).1) sub (singleton_nonempty _)
  rw [mem_singleton] at hv
  rw [← hv,q.neighbor_valence (hh.sub.trans inter_subset_right)]
  exact card_pos.mpr ⟨w,mem_filter.mpr ⟨component_sub (mem_selected.mp hc).1 hw,E⟩⟩

theorem endpoint_budget (hj : q.relevant J) (hh : q.First H J)
    (t : Forest T (q.blockEdges J)) (keep : H ⊆ T) :
    (H \ q.trialEdges T J).card + (∑ p ∈ q.terminals J, q.valence T p) ≤
      2*((q.terminals J).card-2+q.cycles J) + (∑ p ∈ q.terminals J, q.valence H p) +
        (q.isolates J).card := by
  have he := (card_le_card (q.missed_flags hj.1 hh.1 t keep)).trans card_biUnion_le
  have h (v) (hv : v ∈ J) :
      (q.flags H T v).card + 2*(if v ∈ q.ordinary then q.valence H v else 1) +
        (if v ∈ q.terminals J then q.valence T v else 0) ≤ 2*q.valence T v +
        (if v ∈ q.terminals J then q.valence H v else 0) +
        (if v ∈ q.isolates J then 1 else 0) := by
    by_cases ho : v ∈ q.ordinary
    · have no : v ∉ q.terminals J := fun hv => (mem_sdiff.mp hv).2 ho
      rw [ite_eq_right no,ite_eq_right no,add_zero,add_zero]
      exact (q.flag_valence hj.1 hh.1 t keep hv).trans (Nat.le_add_right _ _)
    have ht : v ∈ q.terminals J := mem_sdiff.mpr ⟨hv,ho⟩
    rw [ite_eq_right ho,ite_eq_left ht,ite_eq_left ht,flags]
    split
    · rename_i h
      have := h.1
      change q.valence H v + _ + _ ≤ _
      omega
    rw [card_empty]
    have := q.tree_positive hj.1 t hv
    split
    · omega
    rename_i ni
    have := positive_off_isolate hj hh.1 hv ni
    omega
  have sub : q.isolates J ⊆ J := (filter_subset _ _).trans (q.terminal_sub J)
  have hs := sum_le_sum (s:=J) h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,q.flag_total hh.1,← mul_sum,q.valence_sum t.sub,
    ← sum_filter,← sum_filter,← card_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr (q.terminal_sub J),inter_eq_right.mpr sub] at hs
  have ht := q.basis_card (mem_filter.mp hj.1).1 t
  have ci := q.inside_count hj.1 hh
  have co : (q.terminals J).card + (J ∩ q.ordinary).card = J.card :=
    card_sdiff_add_card_inter ..
  have hK := card_sdiff_add_card_eq_card keep
  have hr := q.rank_excess hj hh.1 t keep
  have := q.rim_two hj
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.endpoint_budget
