import Reservations.CloudJointProgram
import Reservations.CloudKruskalBridgeSide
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

def bridges : H.batch.Network full 0.07204 where
  hh := by constructor <;> norm_num
  apart := H.apart full
  side := fun _ => univ.filter (bridge_side L)
  prior := fun _ j _ => T ∩ L.lowPrefix (d.s (j+1))
  side_stable := fun _ _ _ _ _ _ => Iff.rfl
  prior_stable := fun _ _ _ _ => rfl
  order := fun _ sub => bridge_order full hT (H.sub sub).far
    (fun i hi => miss _ (sub hi)) (H.ends full sub)
  accessible := by
    intro A sub i hi
    have far := H.far i (sub hi)
    let X := chooseAnchor far (full _) (show L.U i ∈ (L.step i).ends from mem_insert_self ..)
    let Y := chooseAnchor far (full _) (show L.V i ∈ (L.step i).ends from
      mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨Z,joined,cover⟩ := bridge_component hT far (full _) X Y
      (H.regular i (sub hi)) (miss _ (sub hi))
    refine ⟨Z,fun x hx y hy => (joined x hx y hy).mono (edgeGraph_mono subset_union_left),?_⟩
    simpa only [mem_filter,mem_univ,true_and] using cover

include H full hT miss in
theorem bridge_bound (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1) :
    (∑ i ∈ S, pay i) ≤ 2.68 * connectorRoom W := by
  refine (H.bridges full hT miss).pays hc hT hn unit ?_
  intro A _ i hi X Y
  simp only [bridges,Orient.loss,mem_filter,mem_univ,true_and]
  exact bridge_charge hc hT (H.tight i hi) (H.positive i hi) (miss i hi) X Y

end Reservations.Manuscript.Sparse.Shore.Quoted
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.bridge_bound
