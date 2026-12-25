import Reservations.CloudJointBridgePay
import Reservations.CloudJointSpinePay
import Reservations.CloudCycleDistant
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Two physical estimates for the remaining regular sites. Every
comparison uses the actual LP vector and the same greedy realization. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff Triangle
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {pay : Fin L.m → ℝ}

theorem quote_distant (P : Prices W pay) (S : Finset (Fin L.m))
    (sub : S ⊆ distant L pay univ) (reg : ∀ i ∈ S, Regular L i)
    (full : ∀ R, (L.localPlan R).Full) : Quoted W pay S := by
  have pos (i) (hi : i ∈ S) : 0 < pay i :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp (sub hi)).1).1).2.1
  refine ⟨pos,fun i hi => P.tight i (pos i hi),reg,?_⟩
  intro i hi X Y
  have far := (P.tight i (pos i hi)).1.far
  have split := (P.pending i (pos i hi)).2.2.2.1
  exact fun eq => Bypass.anchors_separate X Y far (full _) split (congrArg _ eq)

theorem bridge_payment (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (P : Prices W pay) (S : Finset (Fin L.m)) (sub : S ⊆ distant L pay univ)
    (reg : ∀ i ∈ S, Regular L i ∧ ¬ Stayed L i) :
    (∑ i ∈ S, pay i) ≤ 2.68 * connectorRoom W := by
  have H := quote_distant P S sub (fun _ hi => (reg _ hi).1) full
  exact H.bridge_bound full hT (fun _ hi => (reg _ hi).2) hc hn unit

theorem closed_payment (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (P : Prices W pay) (S : Finset (Fin L.m)) (sub : S ⊆ distant L pay univ)
    (reg : ∀ i ∈ S, Regular L i ∧ Stayed L i) :
    (∑ i ∈ S, pay i) ≤ 2 * (2.68 * connectorRoom W) := by
  have H := quote_distant P S sub (fun _ hi => (reg _ hi).1) full
  obtain ⟨A,subA,half,cuts⟩ := weighted_distant hc hT full P sub pay
  exact half.trans (mul_le_mul_of_nonneg_left
    ((H.sub subA).spine_bound full hT cuts (fun i hi => (reg i (subA hi)).2) hc hn unit)
    (by norm_num))

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.bridge_payment
#print axioms Reservations.Manuscript.Sparse.Shore.closed_payment
