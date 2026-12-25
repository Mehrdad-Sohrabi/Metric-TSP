import Reservations.SpokeAdvanceMeanLedger
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Joint residual with actual final-edge refunds in every spoke choice
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w
open PriceIntervals
variable (W : Realized L T) (rx : RationalData x)
  (H : (fundedRequests L p q t l w).Selection) (far : Fin L.m → ℝ)
  (full : ∀ R, (L.localPlan R).Full) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)

/-- The selected cover and the sites already pay part of the bill. Keep
all unused funds, including the contribution from the window balance. -/
def unusedFunds :=
  factorBill W hc + (∑ i ∈ uncovered W rx H far full, netBill rx H far W i) -
    ∑ i, finalBill rx H far W i

include hT in
theorem unusedFunds_nonneg : 0 ≤ unusedFunds W rx H far full hc := by
  rw [unusedFunds,net_total]
  linarith only [uncovered_bound W rx H far full hc hT,factor_value W hc]

def ImprovedRemaining (outstanding child : ℝ) : Prop :=
  ∃ events : Finset ℝ, ∃ P : Spokes.Partition events,
    (∑ i ∈ uncovered W rx H far full, netBill rx H far W i) + outstanding - child +
      spokeCost W hc rx (charge rx full P)
        (meanFee W hc rx full hT P) ≤ unusedFunds W rx H far full hc

theorem improved_ledger {outstanding child : ℝ}
    (h : factorBill W hc + 2.70 * laterValue W hc <
        (∑ i, finalBill rx H far W i) + outstanding - child + earnings rx W →
      (∀ events : Finset ℝ, ∀ P : Spokes.Partition events, factorBill W hc <
        (∑ i, finalBill rx H far W i) + outstanding - child +
          (charge rx full P + 2.70 * Grid.floorPrice L hc)) →
      ImprovedRemaining W rx H far full hc hT outstanding child) :
    MeanLedger W hc rx full hT ((∑ i, finalBill rx H far W i) + outstanding - child) := by
  rcases lt_or_ge (factorBill W hc + 2.70 * laterValue W hc)
    ((∑ i, finalBill rx H far W i) + outstanding - child + earnings rx W) with deficit|paid
  · by_cases paid : ∃ events : Finset ℝ, ∃ P : Spokes.Partition events,
        (∑ i, finalBill rx H far W i) + outstanding - child +
          (charge rx full P + 2.70 * Grid.floorPrice L hc) ≤ factorBill W hc
    · obtain ⟨events,P,price⟩ := paid
      exact ⟨events,P,(add_le_add le_rfl (mean_spoke_paid W hc rx full hT P)).trans price⟩
    obtain ⟨events,P,price⟩ := h deficit fun ev Q =>
      lt_of_not_ge fun he => paid ⟨ev,Q,he⟩
    refine ⟨events,P,?_⟩
    unfold unusedFunds at price
    linarith only [price]
  obtain ⟨Q⟩ : Nonempty (Spokes.Partition ∅) := PriceIntervals.partition _ (by norm_num)
  refine ⟨∅,Q,?_⟩
  rw [spokeCost]
  exact (add_le_add le_rfl (min_le_left _ _)).trans (by linarith only [paid])

theorem ImprovedRemaining.of_cells {outstanding child : ℝ}
    {events : Finset ℝ} (P : Spokes.Partition events)
    (paid : ∀ z, ∀ hz : z ∈ P.cells,
      (∑ i ∈ uncovered W rx H far full, netBill rx H far W i) + outstanding - child +
        spokeCost W hc rx (charge rx full P)
          (FinalRefund.feeBound (levels L rx) (board L rx full) (legal P hz) hc hT W) ≤ 0) :
    ImprovedRemaining W rx H far full hc hT outstanding child :=
  ⟨events,P,(mean_of_pointwise W hc rx full hT P paid).trans
    (unusedFunds_nonneg W rx H far full hc hT)⟩

theorem FinalRefund.fee_le {h : ℝ} (h₀ : h ∈ Set.Ioc 0 0.07204) {b : ℝ}
    (pay : netDue (levels L rx) (board L rx full) h₀ hc hT W ≤ b) :
    FinalRefund.feeBound (levels L rx) (board L rx full) h₀ hc hT W ≤ b :=
  (min_le_left _ _).trans pay

theorem ImprovedRemaining.of_remaining {y child : ℝ}
    (h : Remaining W rx H far full hc hT y child) :
    ImprovedRemaining W rx H far full hc hT y child := by
  obtain ⟨events,P,paid⟩ := h
  refine ImprovedRemaining.of_cells W rx H far full hc hT P fun z hz => ?_
  exact (add_le_add le_rfl (spokeCost_mono W hc rx _
    (FinalRefund.fee_le W rx full hc hT (legal P hz)
      (netDue_le (levels L rx) (board L rx full) (legal P hz) hc hT W)))).trans (paid z hz)

theorem ImprovedRemaining.of_counts {b k : ℕ} {outstanding child : ℝ}
    (price : (b:ℝ)*1.145 + k*1.037 ≤ 14.55)
    {events : Finset ℝ} (P : Spokes.Partition events)
    (paid : ∀ z, ∀ hz : z ∈ P.cells,
      (∑ i ∈ (Route.served W rx H far b k)ᶜ, netBill rx H far W i) + outstanding - child +
      spokeCost W hc rx (charge rx full P)
        (shortfall (levels L rx) (board L rx full) (legal P hz) -
          recovered (h:=cutoff z) (levels L rx) (board L rx full) T) ≤ 0) :
    ImprovedRemaining W rx H far full hc hT outstanding child := by
  refine ImprovedRemaining.of_cells W rx H far full hc hT P fun z hz => ?_
  have sites := Route.remaining_sites W rx H far hc hT full price
  have cost := spokeCost_mono W hc rx (charge rx full P)
    (FinalRefund.fee_le W rx full hc hT (legal P hz)
      (netDue_short (levels L rx) (board L rx full) (legal P hz) hc hT W))
  exact (add_le_add (sub_le_sub (add_le_add sites le_rfl) le_rfl) cost).trans (paid z hz)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.improved_ledger
#print axioms Reservations.Assembly.Discount.Cutoff.ImprovedRemaining.of_counts
