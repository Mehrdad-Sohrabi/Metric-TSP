import Reservations.MarginFunds
import Reservations.SpokeAdvanceCharges

/-! A tour of cost β can supply all five comparisons. Subtract the
baseline of each comparison separately, then pay the common grid terms once. -/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Pricing Column Bands.Schedules
open Assembly.Discount.Cutoff
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {T K : Labels n} (W : Realized L T)
    (hc : IsMetric c) (H D₀ β : ℝ)

def tourGains :=
  shared W hc (3/2+D₀-totalScore W hc H-β)

theorem tour_advances (tour : TourAt c β) : Advances W H D₀ (tourGains W hc H D₀ β) :=
  shared_advances W (tour.mono (le_of_eq (by ring)))

theorem tour_sum : (tourGains W hc H D₀ β).sum =
    (P:ℝ)*(3/2+D₀-β) - (baseline W H).sum := by
  dsimp only [tourGains,shared,totalScore,LinkReduction.score,freed,baseline,PairBudget.Gains.sum]
  ring

/-- Available after the site funds and the common grid charges. -/
def sharedAllowance :=
  (tourGains W hc H D₀ β).sum + atSites L (retained W) -
    ((P:ℝ)*ds*skippedExcess hc x d.u/2 +
      PairBudget.M*(Icap hc x d.u-(ds:ℝ)*Ucap hc x d.u)/2 - PairBudget.fee*Nsites L) -
    ∑ i, localFunds W i

theorem shared_coverage :
    Coverage W hc (tourGains W hc H D₀ β) ((∑ i, localFunds W i) + sharedAllowance W hc H D₀ β) := by
  unfold Coverage sharedAllowance
  exact le_of_eq (by ring)

theorem shared_allowance_ge {a : Additional}
    (h : (improved W hc a).sum ≤ (tourGains W hc H D₀ β).sum) :
    13.51*a.split + 1.04*a.later + 2.70*a.spokes ≤ sharedAllowance W hc H D₀ β := by
  have old := improved_coverage W hc a
  unfold Coverage jointFunds at old
  unfold sharedAllowance
  linarith only [old,h]

theorem shared_allowance_mono {α : ℝ} (h : α ≤ β) :
    sharedAllowance W hc H D₀ β ≤ sharedAllowance W hc H D₀ α := by
  unfold sharedAllowance
  rw [tour_sum,tour_sum]
  have hp : 0 ≤ (P:ℝ) := by norm_num [P]
  linarith only [mul_le_mul_of_nonneg_left h hp]

/-- Exact form after paying the common grid charge. -/
theorem shared_allowance_eq :
    sharedAllowance W hc H D₀ β =
      (P:ℝ)*(3/2+D₀-β-(baseline W H).full-floorPrice L hc) -
        ((P:ℝ)-24.55)*freed W - PairBudget.M*windowBalance L hc - 7.30*W.bonus := by
  rw [sharedAllowance,tour_sum]
  simp only [localFunds,Realized.bonus,sum_add_distrib,←mul_sum]
  dsimp only [baseline,PairBudget.Gains.sum,atSites,PairBudget.fee,Nsites,freed,
    floorPrice,windowBalance,Bands.Schedules.capBonus,Realized.bonus]
  ring

/-- In the default comparison the completion fee has already been
refunded. Keep the remainder of the full-tree credit for the sites. -/
theorem shared_after_spokes {offer earnings child : ℝ}
    (positive : totalScore W hc H ≤ 3/2+D₀-β)
    (connector : (baseline W H).full + (priceSlack W + W.bonus + offer) ≤ 3/2+D₀-β)
    (spokes : (baseline W H).full + (floorPrice L hc +
        (earnings - (18.55 * (priceSlack W - L.joint hc) + child))/2.70) ≤ 3/2+D₀-β) :
    14.55*W.bonus + 21.85*offer +
        (3.30*(priceSlack W - L.joint hc) + 1.04*max 0 (windowBalance L hc) +
          PairBudget.M*(max 0 (windowBalance L hc) - windowBalance L hc)) ≤
      sharedAllowance W hc H D₀ β - earnings + child := by
  have h : (baseline W H).full + freed W + floorPrice L hc + max 0 (windowBalance L hc) ≤
      3/2+D₀-β := by
    apply le_trans _ positive
    dsimp only [baseline,freed,floorPrice,windowBalance,totalScore,LinkReduction.score,Bands.Schedules.joint]
    exact le_of_eq (by ring)
  have hp : 0 ≤ (P:ℝ) - 24.55 := by norm_num [P]
  have exactJoint : L.joint hc = floorPrice L hc + max 0 (windowBalance L hc) := rfl
  rw [shared_allowance_eq,exactJoint,PairBudget.M]
  rw [exactJoint] at spokes
  linear_combination (mul_le_mul_of_nonneg_left h hp) + 21.85*connector + 2.70*spokes

/-- Every admissible legacy choice fits the same allowance at the optimum. -/
theorem optimal_shared_allowance (hn : 3 ≤ n) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T) {a : Additional} :
    let g := metricData hn hc hx unit hK
    Modified W hc (g.H d.u) (g.D d.u) a →
    13.51*a.split + 1.04*a.later + 2.70*a.spokes ≤
      sharedAllowance W hc (g.H d.u) (g.D d.u) (tourOpt c) := by
  intro g modif
  apply shared_allowance_ge
  have h := PairBudget.Gains.bound (PairBudget.Gains.tours hc
    (enhanced_tours W (W.comparison hn hc unit hK hT) (W.positive_part hn hc unit hK)
      (improved_advances W hn hc unit hK hT modif)))
  rw [enhanced_sum] at h
  rw [tour_sum]
  dsimp only [g]
  linarith only [h]

/-- Exact slack of the chosen full tree, before replacing it by the
lower bound from the skipped and capped intervals. -/
theorem full_slack_eq (hn : 3 ≤ n) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T) :
    let g := metricData hn hc hx unit hK
    cost (fun e => d.adjusted (c e)) W.plan.full + priceSlack W + (∑ i, W.balance i) =
      1 + g.D d.u - (Column.u:ℝ) * g.H d.u + ∑ i, W.debit i := by
  intro g
  dsimp only [g]
  rw [W.full,clipping_price hn hc hx unit hK,defect_price hn hc hx unit hK]
  change (∑ e ∈ T, d.adjusted (c e)) + priceSlack W + (∑ i, W.balance i) =
    1 + (lpCost (fun e => d.adjusted (c e)) x - 1) -
    (Column.u:ℝ) * (lpCost (fun e => d.cumulative (c e)) x - ∑ e ∈ K, d.cumulative (c e)) +
    ∑ i, W.debit i
  rw [← L.cumulative_eq_tree hc hT hK]
  have he : lpCost (fun e => d.compress (c e)) x =
      lpCost (fun e => d.adjusted (c e)) x - (Column.u:ℝ) * lpCost (fun e => d.cumulative (c e)) x := by
    unfold lpCost Bands.compress
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [priceSlack,he]
  simp only [Bands.compress, sum_sub_distrib, ← mul_sum]
  ring

end Reservations.Grid
#print axioms Reservations.Grid.shared_coverage
#print axioms Reservations.Grid.tour_advances
#print axioms Reservations.Grid.full_slack_eq
#print axioms Reservations.Grid.optimal_shared_allowance
#print axioms Reservations.Grid.shared_allowance_eq
#print axioms Reservations.Grid.shared_after_spokes
