import Reservations.SiteTodayPrice
import Reservations.SiteTodayCases
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# A selected physical receipt with no graph-construction assumptions (§11)

At a fixed ordinary greedy tree and any finite logarithmic partition,
there is a physical receipt with exactly the computed piece charges
and the minimum completion fee on the chosen replacement graph.
The remaining numerical estimate must cover that fee and the other
site charges with the two connector offers.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules PriceIntervals Grid
set_option maxHeartbeats 3000000
set_option maxRecDepth 10500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} (rx : RationalData x)
  {T K₀ : Labels (n+1)} (W : Realized L T)
  (full : ∀ R, (L.localPlan R).Full) (hc : IsMetric c)
  (hT : Bands.Greedy L.priorityKey T) {events : Finset ℝ}
  (P : Spokes.Partition events)
  (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (hK : IsKruskal (-c) K₀)
local notation "𝒥" => levels L rx
local notation "𝒜" => board L rx full
local notation "𝓂" => metricData hn hc hx unit hK

theorem make_receipt :
    ∃ a, ∃ ha : a ∈ P.cells, ∃ Y,
    ∃ v : Valid (family (𝒥) (𝒜) (legal P ha) hc hT) Y,
    ∃ B : Receipt rx W ((𝓂).H D.u) ((𝓂).D D.u),
      B.charge = charge rx full P ∧
      B.released = exactFee (𝒥) (𝒜) (legal P ha) hc hT Y W v := by
  obtain ⟨a,ha,Y,v,t⟩ := select_graph rx W full hc hT P hn unit hK
  have built := completion_exists (𝒥) (𝒜) (legal P ha) hc hT Y W v
  exact ⟨a,ha,Y,v,⟨_,_,t _ built⟩,rfl,rfl⟩

include full hT in
/-- A graph-free existence corollary, retaining the actual completion
fee in the receipt itself. -/
theorem available_receipt :
    Nonempty (Receipt rx W ((𝓂).H D.u) ((𝓂).D D.u)) := by
  obtain ⟨P⟩ : Nonempty (Spokes.Partition ∅) := PriceIntervals.partition _ (by norm_num)
  obtain ⟨_,_,_,_,B,_⟩ := make_receipt rx W full hc hT P hn unit hK
  exact ⟨B⟩

variable {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  (H : (fundedRequests L p q t l w).Selection) (far : Fin L.m → ℝ) (surviving child : ℝ)

theorem price_receipt
    (fund : ∀ a, ∀ ha : a ∈ P.cells, ∀ Y,
      Valid (family (𝒥) (𝒜) (legal P ha) hc hT) Y →
      ∃ (S R : ConnectorQuote c x) (z : Choice L (original (𝒥) (𝒜) (legal P ha))),
        feasible (𝒥) (𝒜) (legal P ha) hc hT Y z ∧
        (∑ i, caseBill rx H far W i) + surviving - child + charge rx full P +
          2.70 * (fee (𝒥) (𝒜) (legal P ha) hc hT Y W z + floorPrice L hc - W.bonus) ≤
            13.51 * split W hc ((𝓂).H D.u) ((𝓂).D D.u) S +
             1.04 * later W hc ((𝓂).H D.u) ((𝓂).D D.u) R) :
    ∃ (B : Receipt rx W ((𝓂).H D.u) ((𝓂).D D.u)) (S R : ConnectorQuote c x),
      B.CaseRequired hc S R H far surviving child := by
  obtain ⟨a,ha,Y,v,B,ch,release⟩ := make_receipt rx W full hc hT P hn unit hK
  obtain ⟨S,R,z,ok,paid⟩ := fund a ha Y v
  have bound := fee_le (𝒥) (𝒜) (legal P ha) hc hT Y W v ok
  refine ⟨B,S,R,?_⟩
  rw [Receipt.CaseRequired,ch,release]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add bound le_rfl) le_rfl) (by norm_num))) paid

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.make_receipt
#print axioms Reservations.Assembly.Discount.Cutoff.price_receipt
