import Reservations.CloudAchievedGroups
import Reservations.CloudAchievedDirect
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The physical charge at the uniform threshold

Use the prices of the specified connector, spoke and retention
procedures. In particular the three group tests involve only the
actual subsets selected from the positive balances.
-/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 4600000
set_option maxRecDepth 12500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {T K : Labels (n+1)} (W : Realized L T)
    (hc : IsMetric c) (rx : RationalData x) {pay : Fin L.m → ℝ}

theorem paid_at_target (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (pr : Prices W pay)
    (hscore : let g := metricData (by omega) hc hx unit ht
      totalScore W hc (g.H d.u) ≤ 3/2 + g.D d.u - uniform)
    (spokes : let g := metricData (by omega) hc hx unit ht
      uniform ≤ mateTest W hc rx pay (g.H d.u) (g.D d.u))
    (near : uniform ≤ markerCost W pay)
    (cross : uniform ≤ bridgeCost W pay)
    (deep : uniform ≤ spineCost W pay)
    (shift : let g := metricData (by omega) hc hx unit ht
      0 ≤ shiftRoom (g.H d.u) (g.D d.u) (g.residual d.u))
    {tariff direct saving spare debt gain b δ : ℝ}
    {mate : Fin L.m → ℝ}
    (increase : ∀ i, 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) +
        secondaryCredit W i + L.price i * mate i ≤
      max 0 (-pay i) + (Discount.spokeFee L rx i + Discount.mateSpoke L rx i))
    (amount : tariff - saving + spare ≤ (∑ i, pay i) + 18.55 * Early.credit L +
      14.55 * W.bonus + debt - firstReturns hc d (HeadSite.childReturn L) - (poleCost:ℝ)*precision)
    (reclaim : debt ≤ (gamma:ℝ)*gain + tariff - direct + spare + b + (poleCost:ℝ)*precision)
    (score : saving + b ≤ exteriorCredit L uniform + (extCost:ℝ)*δ) :
    let g := metricData (by omega) hc hx unit ht
    direct - (extCost:ℝ)*δ - ((gamma:ℝ) * gain - atSites L mate) -
        (Reservations.Directed.childRoom hc L + exteriorCredit L uniform) + earnings rx W ≤
      sharedAllowance W hc (g.H d.u) (g.D d.u) uniform +
      shiftRoom (g.H d.u) (g.D d.u) (g.residual d.u) := by
  have fees := sum_le_sum (s:=univ) fun i _ => increase i
  simp only [sum_add_distrib] at fees
  have rates := group_prices hc hT full pr near cross deep
  have cash := cash_at_target W hc rx pay hn unit ht hT hscore spokes
  simp only [sum_add_distrib] at cash
  exact direct_cost amount reclaim fees rates (credit_eq L pay) cash
    (add_nonneg (add_nonneg (postSpokeRoom_nonneg W hc hT)
      (firstReturns_nonneg hc d (HeadSite.childReturn_nn L))) shift) score

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.paid_at_target
