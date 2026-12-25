import Reservations.PathCycleTotals
import Reservations.PathReduction
import Reservations.RootChargeLower

/-!
# Top-region correction in Section 6
At most one region can have all vertices as its parent. Its interval
price is bounded by the cost of any tree edge purchased by that
region. Through this edge's threshold, the root component is proper.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid
open Region.Schedule
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n}

theorem price_root (hc : IsMetric c) (d : Bands c x) (r : Fin n) (R : d.Region) :
    27.59 * R.price ≤ chargeTotal hc d.u (roots c r) := by
  have hn : 2 ≤ n := by
    obtain ⟨U,hu,hs⟩ := R.strict
    obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp hs.2
    obtain ⟨w,hw⟩ := hu.nonempty
    have ne : v ≠ w := fun e => hv' (e.symm ▸ hw)
    omega
  obtain ⟨K,ht⟩ := exists_isKruskal hn (-c)
  have hp := R.purchases_card ht
  have h := R.two_children
  obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (R.purchases K).card)
  obtain ⟨hk,he,hi⟩ := (R.mem_buys.mp he).1
  have hl := (d.index_spec e he).1
  rw [hi] at hl
  have hs : d.u ∈ Set.Ioo 1 (Column.mu:ℝ) := by rw [← Bands.factor]; exact d.hu
  exact le_trans (mul_le_mul_of_nonneg_left hl (by norm_num))
    (root_charge_lower (by omega) hc ht hs r hk)

theorem top_correction (hc : IsMetric c) (d : Bands c x) (r : Fin n) :
    topAllowance d ≤ 2 * Paths.Global.rootCharge hc d r := by
  have hs : d.u ∈ Set.Ioo 1 (Column.mu:ℝ) := by rw [← Bands.factor]; exact d.hu
  have nn : 0 ≤ chargeTotal hc d.u (roots c r) := by
    refine sum_nonneg fun t ht => mul_nonneg (jump_nn hc hs ht) ?_
    exact sum_nonneg fun C _ => by unfold rootFee; split <;> norm_num
  unfold Paths.Global.rootCharge
  by_cases hp : ∃ R : d.Region, R.P = univ
  · obtain ⟨R,hR⟩ := hp
    rw [topAllowance,sum_eq_single_of_mem R (mem_univ _),topExtra,ite_eq_left hR]
    · linarith only [price_root hc d r R,nn]
    intro S _ hne
    have hs : S.P ≠ univ := fun h => hne (Region.P_injective (h.trans hR.symm))
    simp [topExtra,hs]
  have no (R : d.Region) : R.P ≠ univ := fun h => hp ⟨R,h⟩
  simp only [topAllowance,topExtra,ite_eq_right (no _),mul_zero,sum_const_zero]
  linarith only [nn]
#print axioms top_correction
end Reservations.Bands.Schedules
