import Reservations.RegionalCreditSweep
import Reservations.LocalPricesPrefix
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Final collection at an achieved normalized price. The five gains enter
only through their weighted sum. This version needs neither a separate
optimality inequality nor a solver for optimal tours. -/
noncomputable section
namespace Reservations.Grid.Achieved
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 4900000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec n} {s : ℝ} {T : Finset (Label n)}
variable (β : ℝ)

theorem sum_bound (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) T) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    (R : Removed n) (g : PairBudget.Gains) (N net : ℝ)
    (cap : g.sum ≤ (P:ℝ)*(3/2-β+(metricData hn hc hx unit ht).D s))
    (lower : net + PairBudget.recovered ((metricData hn hc hx unit ht).H s)
      (skippedExcess hc x s) (Icap hc x s) (Ucap hc x s) N ≤ g.sum) :
    let m := metricData hn hc hx unit ht
    net + (A:ℝ)*removedCap hc x s R - PairBudget.fee*N ≤
      (P:ℝ)*(3/2-β+m.D s-(u:ℝ)*m.H s) - (A:ℝ)*keepCap hc x s R -
      PairBudget.gapPay*skippedExcess hc x s - m.residual s := by
  intro m
  have he : removedCap hc x s R + keepCap hc x s R = Ecap hc x s :=
    (add_comm _ _).trans (active_sum hc hs R (capped x))
  have low := PairBudget.lower (H := m.H s) (I := Icap hc x s)
    (E := removedCap hc x s R + keepCap hc x s R) (N := N) (ucap_le hc x hs)
  have b : net + (A:ℝ)*removedCap hc x s R - PairBudget.fee*N ≤
      (P:ℝ)*(3/2-β+m.D s-(u:ℝ)*m.H s) - (A:ℝ)*keepCap hc x s R -
      PairBudget.gapPay*skippedExcess hc x s -
      PairBudget.residual (Icap hc x s) (removedCap hc x s R+keepCap hc x s R) (Ucap hc x s) := by
    dsimp only [m] at low ⊢
    linarith only [lower,low,cap]
  rw [he,← exact_residual hn hc hx unit ht hs] at b
  exact b

/-- Inputs before applying the five pair multipliers, the grid premium
bound and the universal envelope. The net site charge does not include the
local capped excess or the fee, each of which appears exactly once. -/
def Prepaid (hc : IsMetric c) (x : Vec n) (T : Finset (Label n)) (s : ℝ) (r : Fin n)
    (R : Removed n) (amount : Finset (Fin n) → ℝ) (qExt N net F : ℝ) : Prop :=
  let ε := 3/2-β
  F ≤ (Collection.invV:ℝ)*ε + overRate*overprice c x s -
    (Collection.gapMultiplier:ℝ)*mergeGap c x T s + (d:ℝ)*regionCost hc x r s +
    (Collection.miss:ℝ)*missingMass c x s + (Collection.rootCharge:ℝ)*chargeTotal hc s (roots c r) +
    (extCost:ℝ)*qExt + (poleCost:ℝ)*(ε+precision) +
    (Br:ℝ)*group hc x s R 4 + (Ggap:ℝ)*skippedExcess hc x s + bill hc s R amount +
    (net+(A:ℝ)*removedCap hc x s R-PairBudget.fee*N)

theorem achieved_raw (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) T) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    (r : Fin n) (R : Removed n) (amount : Finset (Fin n) → ℝ)
    (qExt N net F : ℝ) (g : PairBudget.Gains)
    (cap : g.sum ≤ (P:ℝ)*(3/2-β+(metricData hn hc hx unit ht).D s))
    (lower : net + PairBudget.recovered ((metricData hn hc hx unit ht).H s)
      (skippedExcess hc x s) (Icap hc x s) (Ucap hc x s) N ≤ g.sum)
    (exterior : qExt ≤ 3/2-β+precision+(Collection.extMultiplier:ℝ)*missingMass c x s)
    (major : ∀ U ∈ active hc s R, Envelope.Majorized (excess x U) (adjusted x amount U))
    (input : Prepaid β hc x T s r R amount qExt N net F) :
    let m := metricData hn hc hx unit ht
    Nonempty (Collection.Raw (weights hc hx hs r R) (3/2-β)
      (m.H s) (m.D s) (m.residual s) F) := by
  intro m
  obtain ⟨a⟩ := child_prices hc hx hs r R amount major
  refine ⟨⟨missingMass c x s,mergeGap c x T s,regionCost hc x r s,qExt,_,
    missing_bound hc hx hs,?_,formation hc hx hs r R hn unit ht,exterior,a,?_⟩⟩
  · rw [all_excess]
    exact refund hc x r hs
  · have p := sum_bound β hn hc hx unit ht hs R g N net cap lower
    have gap : (Collection.skipped:ℝ) = (Ggap:ℝ) - PairBudget.gapPay := by
      unfold Collection.skipped PairBudget.gapPay
      push_cast
      norm_num
      ring
    have price := over_rate hc hx hs
    unfold Prepaid at input
    dsimp only [weights,m] at input p ⊢
    rw [gap]
    linear_combination input + p + price

end Reservations.Grid.Achieved
#print axioms Reservations.Grid.Achieved.achieved_raw
