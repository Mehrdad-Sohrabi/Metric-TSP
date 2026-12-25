import Reservations.RegionalCreditTarget
import Reservations.RegionalCreditExact
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §15. Evaluate the site comparison at the target. Its increase up to
the actual optimum is covered by the same coefficients as in §14. -/
noncomputable section
namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules Review Assembly
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} {T K : Labels (n+1)}
    (W : Realized L T) (hc : IsMetric c)

theorem pathDebit_growth (ht : IsKruskal (-c) K) (C : ChildTrees D)
    {β : ℝ} (low : uniform ≤ β) :
    pathDebit hc ht W C β ≤ pathDebit hc ht W C uniform +
      (Collection.invV:ℝ)*(β-uniform) := by
  have nn : 0 ≤ (Collection.invV:ℝ) := by
    exact_mod_cast (by decide +kernel : 0 ≤ Collection.invV)
  have spare := mul_nonneg nn (sub_nonneg.mpr low)
  let links := ((C.fullPrescription K).withMid ∅).links L hc ht
  let f := fun a => links.path - pathAt hc links W L.sideCredit a +
    atSites L (Paths.Global.improvement L)
  change min (-((R:ℝ)*L.art)) (f β) ≤ min (-((R:ℝ)*L.art)) (f uniform) +
    (Collection.invV:ℝ)*(β-uniform)
  rcases le_total (-((R:ℝ)*L.art)) (f uniform) with cheap|tight
  · rw [min_eq_left cheap]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right spare)
  rw [min_eq_right tight]
  refine (min_le_right _ _).trans (le_of_eq ?_)
  unfold f pathAt
  ring

theorem transfer_at_target {H D₀ residual β cost accounted direct credit earned : ℝ}
    (low : uniform ≤ β)
    (tariff : cost ≤ accounted)
    (physical : cost ≤ direct + ((Collection.invV:ℝ) + (poleCost:ℝ))*(β-uniform))
    (funded : min accounted direct - credit + earned ≤
      sharedAllowance W hc H D₀ uniform + shiftRoom H D₀ residual +
        (extCost:ℝ)*(β-uniform)) :
    cost - credit + earned ≤ sharedAllowance W hc H D₀ β + finalRoom H D₀ residual β := by
  have rate : 0 ≤ (Collection.invV:ℝ) + (poleCost:ℝ) :=
    by exact_mod_cast (by decide +kernel : 0 ≤ Collection.invV + poleCost)
  have total : cost ≤ min accounted direct +
      ((Collection.invV:ℝ) + (poleCost:ℝ))*(β-uniform) := by
    rcases le_total accounted direct with h|h
    · rw [min_eq_left h]
      exact tariff.trans (le_add_of_nonneg_right (mul_nonneg rate (sub_nonneg.mpr low)))
    rwa [min_eq_right h]
  have base_eq : (Column.base:ℝ) = (Collection.invV:ℝ) + (P:ℝ) := by
    simp [Column.base,Collection.invV]
  rw [finalRoom,base_eq,sharedAllowance,tour_sum]
  rw [sharedAllowance,tour_sum] at funded
  linear_combination total + funded

end Reservations.Manuscript
#print axioms Reservations.Manuscript.transfer_at_target
