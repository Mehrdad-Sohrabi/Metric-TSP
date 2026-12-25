import Reservations.SoftTodayFlags

/-!
# Marked terminals and failed links use one shared incidence count

Reserve one completion endpoint at each isolate. A remaining terminal
hit cancels at most one mark. At an ordinary hit at most two heavy
labels, including charges to adjacent marks, need to be covered.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4100000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J D : Finset (Piece n)}
  {H T : Labels q.final.card}

theorem terminal_flag_cost (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (sub : D ⊆ q.terminals J \ q.isolates J)
    (more : ∀ p ∈ D, q.valence H p < q.valence T p) :
    (∑ i ∈ J ∩ q.ordinary, (q.flags H T i).card) + 2*(q.isolates J).card + 2*D.card ≤
      4*(T \ H).card := by
  have cost (p) (hp : p ∈ q.terminals J) :
      q.valence H p + (if p ∈ q.isolates J then 1 else 0) +
        (if p ∈ D then 1 else 0) ≤ q.valence T p := by
    by_cases hi : p ∈ q.isolates J
    · have hz : q.valence H p = 0 := by
        rw [q.neighbor_valence (hh.sub.trans inter_subset_right),card_eq_zero]
        refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
        exact q.isolated_out hj hh.sub
          (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,v,(mem_filter.mp hv).2⟩) hi
      have hn : p ∉ D := fun he => (mem_sdiff.mp (sub he)).2 hi
      rw [ite_eq_left hi,ite_eq_right hn,hz,zero_add,add_zero]
      exact q.tree_positive hj ht (mem_sdiff.mp hp).1
    rw [ite_eq_right hi,add_zero]
    split
    next h => exact more _ h
    rw [add_zero]
    exact card_le_card (q.linksAt_mono keep p)
  have hi := sum_le_sum cost
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr
      (show q.isolates J ⊆ q.terminals J from filter_subset _ _),
    inter_eq_right.mpr (sub.trans sdiff_subset)] at hi
  have hJ := q.valence_sum ht.sub
  have hH := q.valence_sum (hh.sub.trans inter_subset_right)
  rw [← sum_inter_add_sum_sdiff _ q.ordinary,← terminals] at hJ hH
  have hF := sum_le_sum (s:=J ∩ q.ordinary) (fun u hu => by
    have h := q.flag_valence hj hh ht keep (mem_inter.mp hu).1
    rw [ite_eq_left (mem_inter.mp hu).2] at h
    exact h)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hF
  have := card_sdiff_add_card_eq_card keep
  omega

theorem marked_flag_cost (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T) (hn : 2 ≤ (q.terminals J).card)
    (sub : D ⊆ q.largeEnds J \ q.isolates J) :
    (H \ q.trialEdges T J).card + D.card + (q.innerMiss H T J).card +
      2*(q.isolates J).card ≤ (q.denseEdges H T J).card + 4*(T \ H).card := by
  let C := D.filter (q.clearAt H T J)
  let V := D \ C
  let W := V.filter fun p => q.valence H p < q.valence T p
  have sc : C ⊆ D := filter_subset _ _
  have sv : V ⊆ D := sdiff_subset
  have sw : W ⊆ V := filter_subset _ _
  have sd : D ⊆ q.terminals J := sub.trans (sdiff_subset.trans (filter_subset _ _))
  have sa : D ⊆ q.terminals J \ q.isolates J := fun p hp =>
    mem_sdiff.mpr ⟨sd hp,(mem_sdiff.mp (sub hp)).2⟩
  have ha := terminal_flag_cost hj hh ht keep (sw.trans (sv.trans sa))
    (fun _ h => (mem_filter.mp h).2)
  have hb := terminal_count hj hh ht hn (sc.trans (sub.trans sdiff_subset))
    (fun _ h => (mem_filter.mp h).2)
  have hc := count_ordinary_flags hj hh ht keep
    (show V \ W ⊆ q.terminals J from sdiff_subset.trans (sv.trans sd))
    (fun _ h h' => (mem_sdiff.mp (mem_sdiff.mp h).1).2
      (mem_filter.mpr ⟨sv (mem_sdiff.mp h).1,h'⟩))
    (fun _ h => le_of_not_gt fun h' => (mem_sdiff.mp h).2
      (mem_filter.mpr ⟨(mem_sdiff.mp h).1,h'⟩))
  have ve : V.card + C.card = D.card := card_sdiff_add_card_eq_card sc
  have we : (V \ W).card + W.card = V.card := card_sdiff_add_card_eq_card sw
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.marked_flag_cost
