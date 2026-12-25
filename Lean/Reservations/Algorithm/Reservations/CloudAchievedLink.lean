import Reservations.CloudAchievedRows
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Collection after all offers have been measured against the same
computed cost. The sum bound follows from the definition of the five
increments and the actual price used in each one. -/
noncomputable section
namespace Reservations.Grid.Achieved
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
    {L : D.Schedules hx} {T K₀ : Finset (Label n)} (W : Realized L T)

/-- Deduct the same amount from the remaining pair bill and the price
to be collected. The actual signed cover is left unchanged. -/
theorem machine_collection (β : ℝ) (hn : 3 ≤ n) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K₀)
    (r : Fin n) (a : Charges n) (F δ : ℝ)
    (cov : Coverage W hc (tourGains W hc ((metricData hn hc hx unit ht).H D.u) ((metricData hn hc hx unit ht).D D.u) β) (a.pairSaving - atSites L (fixedSurplus W) - δ))
    (ext : a.qExt ≤ 3/2-β+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (maj : ∀ U ∈ active hc D.u L.removals, Envelope.Majorized (excess x U) (adjusted x a.amount U))
    (comp : PriceRows β hc K₀ W r a F) :
    let m := metricData hn hc hx unit ht
    Nonempty (Collection.Raw (weights hc hx (shift_ok D) r L.removals) (3/2-β)
      (m.H D.u) (m.D D.u) (m.residual D.u) (F-δ)) := by
  let m := metricData hn hc hx unit ht
  let inc := tourGains W hc (m.H D.u) (m.D D.u) β
  have cap : (enhanced W (m.H D.u) inc).sum ≤ (P:ℝ)*(3/2-β+m.D D.u) := by
    rw [enhanced_sum]
    dsimp only [inc]
    rw [tour_sum]
    exact le_of_eq (by ring)
  refine achieved_raw β hn hc hx unit ht (shift_ok D) r L.removals a.amount a.qExt (Nsites L)
    (netNeed W (a.pairSaving - atSites L (fixedSurplus W) - δ)) (F-δ)
    (enhanced W _ inc) cap (enhanced_credit W hc _ cov) ext maj ?_
  have h := aggregate β comp
  unfold Prepaid netNeed at h ⊢
  dsimp only at h ⊢
  linarith only [h]

end Reservations.Grid.Achieved
#print axioms Reservations.Grid.Achieved.machine_collection
