import Reservations.PathExactPremium

/-!
# Section 6.4, the LP budget of both searches and the removed pairs

The search labels and the pairs are disjoint by first removal.
A unit price for each selected link and for each attachment is
precisely the merger-tree value. The sum of the remaining premiums
pays the excess and descendant terms of the manuscript's ideal cost.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Search Route Schedules
set_option maxHeartbeats 3100000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : d.Schedules hx) {K : Labels n}

def pairAllowance := ∑ R, ∑ s ∈ (L.localPlan R).steps, ∑ e ∈ picked s, L.exactFunds e

theorem split_funds (chords : ∀ R, Labels (L.localPlan R).final.card) (hc : IsMetric c) :
    pairAllowance L + available L (L.quoted chords) ≤ ∑ e ∈ edgeFinset n, L.exactFunds e := by
  have ht : (∑ R : d.Region, ∑ e ∈ owners R, L.exactFunds e) ≤
      ∑ e ∈ edgeFinset n, L.exactFunds e := by
    rw [← sum_biUnion separated_owners]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ h _ => L.exactFunds_nn hc h)
    intro e he
    obtain ⟨R,_,h⟩ := mem_biUnion.mp he
    exact (mem_filter.mp h).1
  rw [pairAllowance,available,← sum_add_distrib]
  refine le_trans (sum_le_sum fun R _ => ?_) ht
  apply le_trans _ ((L.localPlan R).pooled hc L.exactFunds (fun _ h => L.exactFunds_nn hc h))
  rw [mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun _ h => L.final_available chords hc h)

variable {L} {S : ∀ R, (L.localPlan R).PriceSeed}

theorem rank_total (P : PriceFamily L S) (hc : IsMetric c) (ht : IsKruskal (-c) K) :
    P.units + attachments L = ∑ e ∈ K, basePrice d.u (c e) := by
  rw [units,attachments,← sum_add_distrib,← d.merger_total ht hc]
  refine sum_congr rfl fun R _ => ?_
  rw [mul_comm R.price]
  exact L.at_rank R ⟨(P.search R).search.sub,(P.search R).search.forest,(P.search R).search.complete⟩

variable {chords : ∀ R, Labels (L.localPlan R).final.card}
  (P : PriceFamily L (L.quoted chords))

theorem price_budget (hc : IsMetric c) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) :
    P.units + attachments L + pairAllowance L + available L (L.quoted chords) + lpCost c x/2 ≤
      ideal L K := by
  have h := split_funds L chords hc
  rw [L.exactFunds_total K] at h
  rw [P.rank_total hc ht,ideal]
  unfold Paths.Search.threshold at h
  linarith only [h,unit]

end Reservations.Grid.PriceFamily
