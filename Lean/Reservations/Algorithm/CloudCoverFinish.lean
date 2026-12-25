import CloudCoverMasks
import CloudCoverEdgesTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Shortcutting the chosen groups in the original price units.
The price proof may have used a normalized copy of the metric.
The Euler algorithm sees only city numbers and edge copies. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Cover RecursiveTSP.Pricing Purchase
open scoped Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 8900

variable {n m : ℕ} {u : Grouped} {x : Decisions} {d : Prices n}
    {least : Fin m → Edge n} {c : Vec n} {budget scale : ℝ}

theorem Selected.repair (h : Selected c u x budget) (hn : 3 ≤ n)
    (hd : Metric d) (positive : 0 < scale) (units : ∀ e, realCost d e = c e * scale) :
    ∃ ht : MetricTSP.IsTour n (repairTour (n,u,x)), cycleCost d ht ≤ budget * scale := by
  cases h with
  | @ofRows m K _ G b r hl hs even value =>
    let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    obtain ⟨ht,costBound⟩ := Cable.paid_shortcut hn _ (intMatrix_metric hd) r.output
      (Groups.repaired_loopless hl b) (G.repaired_connected b hs) (G.repaired_even b even)
    have scaleEq : cost (MetricTSP.symCost (intMatrix d)) (G.repaired b) =
        (multiplier (table d) : ℝ) * (cost c (G.repaired b) * scale) := by
      unfold cost
      rw [← Multiset.sum_map_mul_right,← Multiset.sum_map_mul_left]
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro e _
      rw [symCost_scaled hd, units]
    rw [tourCost_scaled hn hd ht,scaleEq,G.cost_repaired] at costBound
    exact ⟨ht,(le_of_mul_le_mul_left costBound (Nat.cast_pos.mpr
      (multiplier_pos _))).trans (mul_le_mul_of_nonneg_right value positive.le)⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.Selected.repair
