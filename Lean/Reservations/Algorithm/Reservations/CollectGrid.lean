import Reservations.Ledger
import Reservations.Retention

/-!
# Recover all grid-side hypotheses of the final collection inequality

An arbitrary removal set selects the two child ledgers. The input at each
remaining child is its raw local price, before either the truncated credit
or the refund. Five actual tour inequalities replace the upper bound on
their weighted sum. The signed residual is derived without a pointwise sign
condition. The hypotheses on the graph constructions are stated explicitly.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP Column
open scoped Classical
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {s : ℝ} {T : Finset (Label n)}

def overRate : ℝ := ((1:ℝ)/h-1)/v

theorem over_rate (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) :
    overRate * overprice c x s ≤ (Collection.premiumRate:ℝ)*internalPrice hc s x := by
  have nn : 0 ≤ overRate := by
    have h' : (0:ℚ) ≤ (1/h-1)/v := by decide +kernel
    unfold overRate
    exact_mod_cast h'
  have he : (Collection.premiumRate:ℝ) = overRate * rho/2 := by
    unfold Collection.premiumRate overRate
    push_cast
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (overprice_bound hc hx hs) nn).trans_eq (by ring)

theorem pair_cost (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) T) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    (R : Removed n) (g : PairBudget.Gains) (N net : ℝ)
    (tours : ∀ a ∈ [g.skip,g.full,g.split,g.later,g.spokes],
      TourAt c (3/2+(metricData hn hc hx unit ht).D s-a))
    (lower : net + PairBudget.recovered ((metricData hn hc hx unit ht).H s)
      (skippedExcess hc x s) (Icap hc x s) (Ucap hc x s) N ≤ g.sum) :
    let m := metricData hn hc hx unit ht
    net + (A:ℝ)*removedCap hc x s R - PairBudget.fee*N ≤
      (P:ℝ)*(3/2-tourOpt c+m.D s-(u:ℝ)*m.H s) - (A:ℝ)*keepCap hc x s R -
      PairBudget.gapPay*skippedExcess hc x s - m.residual s := by
  intro m
  have he : removedCap hc x s R + keepCap hc x s R = Ecap hc x s :=
    (add_comm _ _).trans (active_sum hc hs R (capped x))
  have b := PairBudget.pair_total (Er := removedCap hc x s R) (Ek := keepCap hc x s R)
    (PairBudget.Gains.tours hc tours) (ucap_le hc x hs) lower
  rw [he,← exact_residual hn hc hx unit ht hs] at b
  exact b

/-- Inputs before applying the five pair multipliers, the grid premium
bound and the universal envelope. The net site charge does not include the
local capped excess or the fee, each of which appears exactly once. -/
def Before (hc : IsMetric c) (x : Vec n) (T : Finset (Label n)) (s : ℝ) (r : Fin n)
    (R : Removed n) (amount : Finset (Fin n) → ℝ) (qExt N net F : ℝ) : Prop :=
  let ε := 3/2-tourOpt c
  F ≤ (Collection.invV:ℝ)*ε + overRate*overprice c x s -
    (Collection.gapMultiplier:ℝ)*mergeGap c x T s + (d:ℝ)*regionCost hc x r s +
    (Collection.miss:ℝ)*missingMass c x s + (Collection.rootCharge:ℝ)*chargeTotal hc s (roots c r) +
    (extCost:ℝ)*qExt + (poleCost:ℝ)*(ε+precision) +
    (Br:ℝ)*group hc x s R 4 + (Ggap:ℝ)*skippedExcess hc x s + bill hc s R amount +
    (net+(A:ℝ)*removedCap hc x s R-PairBudget.fee*N)

theorem collect (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) T) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    (r : Fin n) (R : Removed n) (amount : Finset (Fin n) → ℝ)
    (qExt N net F : ℝ) (g : PairBudget.Gains)
    (tours : ∀ a ∈ [g.skip,g.full,g.split,g.later,g.spokes],
      TourAt c (3/2+(metricData hn hc hx unit ht).D s-a))
    (lower : net + PairBudget.recovered ((metricData hn hc hx unit ht).H s)
      (skippedExcess hc x s) (Icap hc x s) (Ucap hc x s) N ≤ g.sum)
    (exterior : qExt ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x s)
    (major : ∀ U ∈ active hc s R, Envelope.Majorized (excess x U) (adjusted x amount U))
    (input : Before hc x T s r R amount qExt N net F) :
    let m := metricData hn hc hx unit ht
    Nonempty (Collection.Raw (weights hc hx hs r R) (3/2-tourOpt c)
      (m.H s) (m.D s) (m.residual s) F) := by
  intro m
  obtain ⟨a⟩ := child_prices hc hx hs r R amount major
  refine ⟨⟨missingMass c x s,mergeGap c x T s,regionCost hc x r s,qExt,_,
    missing_bound hc hx hs,?_,formation hc hx hs r R hn unit ht,exterior,a,?_⟩⟩
  · rw [all_excess]
    exact refund hc x r hs
  · have p := pair_cost hn hc hx unit ht hs R g N net tours lower
    have gap : (Collection.skipped:ℝ) = (Ggap:ℝ) - PairBudget.gapPay := by
      unfold Collection.skipped PairBudget.gapPay
      push_cast
      norm_num
      ring
    have price := over_rate hc hx hs
    unfold Before at input
    dsimp only [weights,m] at input p ⊢
    rw [gap]
    linear_combination input + p + price

end Reservations.Grid
