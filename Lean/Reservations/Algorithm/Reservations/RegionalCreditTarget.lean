import Reservations.RegionalCreditFunds
import Reservations.JointSweep
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Use the shift and the tour at the precision of the final comparison.
On a hypothetical counterexample, the actual excess over the target
increases the available credit by exactly the coefficient in the raw sum. -/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 3800000
set_option maxRecDepth 9500

def shiftRoom (H D₀ residual : ℝ) :=
  shiftLimit (margin:ℝ) - ((Q:ℝ)*H + (P:ℝ)*D₀ - residual)

def finalRoom (H D₀ residual β : ℝ) :=
  shiftRoom H D₀ residual + ((base:ℝ) + (extCost:ℝ) + (poleCost:ℝ))*(β-uniform)

theorem shiftRoom_nonneg {Δ H D₀ residual : ℝ} (tight : Δ ≤ (margin:ℝ))
    (good : (Q:ℝ)*H + (P:ℝ)*D₀ - residual ≤ shiftLimit Δ) :
    0 ≤ shiftRoom H D₀ residual := by
  have hr : 0 ≤ (Hrho:ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ Hrho)
  have hq : 0 ≤ (Q:ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ Q)
  exact sub_nonneg.mpr (good.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left tight hq) le_rfl) hr))

theorem finalRoom_nonneg {H D₀ residual β : ℝ} (h : 0 ≤ shiftRoom H D₀ residual)
    (low : uniform ≤ β) : 0 ≤ finalRoom H D₀ residual β := by
  have rate : 0 ≤ (base:ℝ) + (extCost:ℝ) + (poleCost:ℝ) :=
    by exact_mod_cast (by decide +kernel : 0 ≤ base + extCost + poleCost)
  exact add_nonneg h (mul_nonneg rate (sub_nonneg.mpr low))

theorem at_target {H D₀ residual β F : ℝ} {w : Weights} (low : uniform ≤ β)
    (grid : w.sum ≤ 2*H)
    (raw : Collection.Raw w (3/2-β) H D₀ residual (F - finalRoom H D₀ residual β))
    (cover : β ≤ meanBudget F + (debit:ℝ)) : False := by
  let b : Comparison (margin:ℝ) :=
    ⟨w, peak, peak, peak, peak, H, D₀, residual - shiftRoom H D₀ residual, (margin:ℝ), F,
      _, le_rfl, le_rfl, le_rfl, le_rfl, grid, le_rfl,
      by
        have paid := raw.bound
        unfold finalRoom uniform at paid
        linear_combination paid,
      by unfold shiftRoom shiftLimit; exact le_of_eq (by ring),
      Analysis.retention_bound, by
        unfold uniform at low
        unfold meanBudget at cover
        linarith only [low,cover]⟩
  exact (lt_irrefl _ b.strict)

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
    {L : D.Schedules hx} {T K₀ : Finset (Label n)} (W : Realized L T)

/-- Deduct the same amount from the remaining pair bill and the price
to be collected. The actual signed cover is left unchanged. -/
theorem collect_less (hn : 3 ≤ n) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K₀)
    (r : Fin n) (a : Charges n) (inc : PairBudget.Gains) (F δ : ℝ)
    (full : TourAt c (3/2+(metricData hn hc hx unit ht).D D.u-
      (u:ℝ)*(metricData hn hc hx unit ht).H D.u-∑ i, W.gain i))
    (skip : TourAt c (3/2+(metricData hn hc hx unit ht).D D.u-
      (u:ℝ)*(metricData hn hc hx unit ht).H D.u-∑ i, max 0 (W.gain i)))
    (adv : Advances W ((metricData hn hc hx unit ht).H D.u)
      ((metricData hn hc hx unit ht).D D.u) inc)
    (cov : Coverage W hc inc (a.pairSaving - atSites L (fixedSurplus W) - δ))
    (ext : a.qExt ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (maj : ∀ U ∈ active hc D.u L.removals, Envelope.Majorized (excess x U) (adjusted x a.amount U))
    (comp : Comparisons hc K₀ W r a F) :
    let m := metricData hn hc hx unit ht
    Nonempty (Collection.Raw (weights hc hx (shift_ok D) r L.removals) (3/2-tourOpt c)
      (m.H D.u) (m.D D.u) (m.residual D.u) (F-δ)) := by
  refine collect hn hc hx unit ht (shift_ok D) r L.removals a.amount a.qExt (Nsites L)
    (netNeed W (a.pairSaving - atSites L (fixedSurplus W) - δ)) (F-δ)
    (enhanced W _ inc) (enhanced_tours W full skip adv) (enhanced_credit W hc _ cov) ext maj ?_
  have h := combine_full comp
  unfold Before netNeed at h ⊢
  dsimp only at h ⊢
  linarith only [h]

end Reservations.Grid
#print axioms Reservations.Grid.at_target
#print axioms Reservations.Grid.collect_less
