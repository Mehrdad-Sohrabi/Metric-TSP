import CloudJointStatic
import Reservations.CloudJointBridgePay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A contact outside the final children supplies a strict separation
of top classes. The class reduction therefore pays the full premium. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore.Quoted
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff Triangle
set_option maxHeartbeats 2200000
set_option maxRecDepth 8900
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {S : Finset (Fin L.m)} {pay : Fin L.m → ℝ}
  (H : Quoted W pay S) (full : ∀ R, (L.localPlan R).Full)
  (hT : Bands.Greedy L.priorityKey T)
  (miss : ∀ i ∈ S, ¬Stayed L i)

open Paper.Cable
variable {code : ℤ ↪ ℕ} {b : Paper.Cable.Board.Board}

include H full hT miss in
theorem bridge_machine (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (ok : (H.bridges full hT miss).BoardSpec code b) :
    let N := H.bridges full hT miss
    let ans := Paper.Cable.Board.run b
    let v := Paper.Cable.read H.batch.sites.card ans.1
    let kit := ((N.play hT).certified v)
    ans.1.length = H.batch.sites.card ∧ Copies (copies univ kit.kept) ans.2 ∧
    kit.orders.decisions kit.kept ∧ TourAt c (N.replayPrice hT v) ∧
      N.replayPrice hT v ≤ Batch.Network.priceCap W (∑ i ∈ S, pay i) := by
  refine (H.bridges full hT miss).static_batch (pay:=pay) hT (fun _ => rfl)
    (fun _ _ => rfl) ok hc hn unit ?_
  intro A _ i hi X Y
  simp only [bridges,Orient.loss,mem_filter,mem_univ,true_and]
  exact bridge_charge hc hT (H.tight i hi) (H.positive i hi) (miss i hi) X Y

include H full hT miss in
theorem bridge_cap (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (ok : (H.bridges full hT miss).BoardSpec code b) :
    TourAt c (Batch.Network.priceCap W (∑ i ∈ S, pay i)) := by
  obtain ⟨_,_,_,tour,bound⟩ := H.bridge_machine full hT miss hc hn unit ok
  exact tour.mono bound

end Reservations.Manuscript.Sparse.Shore.Quoted
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.bridge_machine
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.bridge_cap
#print axioms Reservations.Paper.Cable.Board.run_poly
