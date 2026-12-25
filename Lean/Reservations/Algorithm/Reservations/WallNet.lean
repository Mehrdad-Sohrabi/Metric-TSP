import Reservations.WallTails
import Reservations.WallSwitchMean
import Reservations.HeadT1Root
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8. Only the price of the additional retention minus the
loss that it avoids has to be added to the existing site estimate. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadT1
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d)
  (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
  (root : Fin n) (rule : RetRule n)
  (price : (Finset (Fin n) → Prop) → Finset (Finset (Fin n)) → ℝ)
local notation "E" => everyEdge d hx
local notation "W" => siteWeights C L hc ht (T:=T) root
local notation "saves" => saved hn C L hc ht (T:=T) root rule
local notation "prior" => lossBound hn C L hc ht (T:=T) root

def net (z : ℝ) :=
  price (procKeep x root rule z) (procWalls x root rule z) - saves z

theorem net_integrable (nn : ∀ K S, 0 ≤ price K S) :
    IntervalIntegrable (net hn C L hc ht (T:=T) root rule price) MeasureTheory.volume 0 1 := by
  have constant : Retention.FallsBetween (keepBreaks x root)
      (fun z => price (procKeep x root rule z) (procWalls x root rule z)) := by
    intro z w _ zw _ free
    exact (congrArg₂ price (procKeep_const x root rule zw free)
      (procWalls_const x root rule zw free)).symm.le
  have stops : Retention.FallsBetween (keepBreaks x root) (saves) := by
    intro z w _ zw _ free
    unfold saved
    rw [initKeep_const x root zw free,procKeep_const x root rule zw free]
  exact (constant.integrable (fun _ _ => nn _ _)).sub
    (stops.integrable (fun z _ => saved_nn hn C L hc ht (T:=T) root rule z))

local notation "extra" => net hn C L hc ht (T:=T) root rule price

theorem net_estimate (hn2 : 2 ≤ n) (nn : ∀ K S, 0 ≤ price K S) :
    (∫ z in (0:ℝ)..1, amount hn C L hc ht hn2 hT root rule price z) ≤
      2 * chargeTotal hc d.u (roots c root) + reachedLoss hn C (E) hc ht (T:=T) (W) root +
        Grid.bill hc d.u (E).removals (rootOrRestore x root) - attachmentTotal C L hc ht (T:=T) +
        switchMean hn C L hc ht (T:=T) root + (∫ z in (0:ℝ)..1, extra z) := by
  obtain ⟨hℓ,loss⟩ := loss_average hn C L hc ht (T:=T) root
  have hf := net_integrable hn C L hc ht (T:=T) root rule price nn
  have dom (z : ℝ) (_ : z ∈ Set.Ioo (0:ℝ) 1) :
      running hn C L hc ht hT root rule price z ≤ prior z + extra z := by
    unfold running net
    linarith only [bound_with_stops hn C L hc ht hT root rule z]
  have cap := mean_bound hn C L hc ht hn2 hT root rule price nn
    (f:=fun z => prior z + extra z) (hℓ.add hf) dom
  rw [intervalIntegral.integral_add hℓ hf] at cap
  linarith only [cap,loss,HeadT1.clear_all C (E) hc ht (T:=T) root]

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.net_estimate
