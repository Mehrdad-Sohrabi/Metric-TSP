import Reservations.PathAdvanceCover
import Reservations.PathAdvanceExcess
import Reservations.PathMiddleSum
import Reservations.PathCoveringBill

/-!
# §6. A sufficient price depending only on the optimized bases

Every extension of the child forest pays the same upper bound on the
path rank. The retained margins also apply to every extension. Thus one
Hamiltonian cycle below this threshold suffices for all the extensions.
The second theorem supplies it directly from the Kruskal tree.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Paths.Polygon.Problem
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K T : Labels n}
  {S : ∀ R, (L.localPlan R).PriceSeed} (P : PriceFamily L S)

def guaranteedPrice (hc : IsMetric c) (r : Fin n) (K : Labels n) (W : Schedules.Realized L T) :=
  witnessPrice (pathRoom hc L r) L.sideContacts K W P.coveredRank (α*P.middleTotal)

theorem payment_of_tour (hc : IsMetric c) (r : Fin n) (ht : IsKruskal (-c) K)
    (W : Schedules.Realized L T) (tour : TourAt c (P.guaranteedPrice hc r K W))
    (C : ChildTrees d) (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R) :
    ∃ g u, PaperComparisons hc (P.markedLinks hc ht sub) W r g u := by
  exact paperComparisons_of_price (P.rank_under_cap hc ht C sub) (P.middle_paid hc ht sub) tour

theorem payment_of_tree (hn : 3 ≤ n) (hc : IsMetric c) (r : Fin n) (ht : IsKruskal (-c) K)
    (W : Schedules.Realized L T)
    (cheap : (∑ e ∈ K, c e) + lpCost c x / 2 ≤ P.guaranteedPrice hc r K W)
    (C : ChildTrees d) (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R) :
    ∃ g u, PaperComparisons hc (P.markedLinks hc ht sub) W r g u := by
  obtain ⟨v,w,hw,h⟩ := tour_of_tree hn hc hx ht.1
  exact P.payment_of_tour hc r ht W ⟨v,w,hw,h.trans cheap⟩ C sub

/-- For a schedule with no sites, all that is needed in the low-excess
range is to pay the forest from the nonroot terms. -/
theorem payment_of_low_excess (hn : 3 ≤ n) (hc : IsMetric c) (r : Fin n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) (W : Schedules.Realized L T)
    (no : L.m = 0)
    (small : chargeTotal hc d.u (cells c x) ≤ 1.48*chargeTotal hc d.u (roots c r))
    (enough : P.coveredRank + wi*chargeTotal hc d.u (roots c r) ≤
      pathRoom hc L r + ordinaryPay L)
    (C : ChildTrees d) (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R) :
    ∃ g u, PaperComparisons hc (P.markedLinks hc ht sub) W r g u := by
  have nn : 0 ≤ P.middleTotal :=
    sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
        (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_left _ _)))
  exact P.payment_of_tree hn hc r ht W
    (tree_under_witness hn hc unit ht L.sideContacts W r small (no_site_paid _ _ no) enough
      (mul_nonneg ((Rat.cast_nonneg (K:=ℝ)).mpr Paths.Price.triangle.1) nn)) C sub

end Reservations.Grid.PriceFamily
#print axioms Reservations.Grid.PriceFamily.payment_of_tour
#print axioms Reservations.Grid.PriceFamily.payment_of_tree

#print axioms Reservations.Grid.PriceFamily.payment_of_low_excess
