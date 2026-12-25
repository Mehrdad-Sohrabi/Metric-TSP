import Reservations.JointSurplus
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! A sweep that allows the full fixed credit and the retained list bonus. -/
noncomputable section
namespace Reservations.FundedSweep
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules Grid
open MeasureTheory
set_option maxHeartbeats 3200000
section
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)}


structure Local (hc : IsMetric c) (K₀ : Finset (Label n)) (W : Realized L T) (H D₀ : ℝ) where
  r : Fin n
  tab : Retention.Table
  a : Items n
  credit : D.Region → Bands.Region.Step n → ℝ
  inc : PairBudget.Gains
  buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    Purchase.Offer.Diagram.AtFirstPrice c tab z a.common (mergeGap c x K₀ D.u) a.fix
  adv : Advances W H D₀ inc
  cov : Coverage W hc inc (a.pairSaving - atSites L (fixedSurplus W))
  ext : a.qExt ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u
  maj : ∀ U ∈ active hc D.u L.removals, Envelope.Majorized (Grid.excess x U) (adjusted x (a.charges L r credit tab).amount U)
  comp : Reduced hc K₀ W r a credit tab

open ProjectionBound (band)

variable (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))

def Request : Prop :=
  let D := band c x s hs
  let L := provided D hx
  let m := metricData hn hc hx unit ht
  (∀ R, (L.localPlan R).Full) →
  ∀ T, Bands.Greedy L.priorityKey T → ∀ W : Realized L T,
    Nonempty (Local hc K₀ W (m.H s) (m.D s))

theorem sweep (req : Request hn hc hx unit ht s hs) :
    ∃ (a : Retention.SignedProjectionSweep c (metricData hn hc hx unit ht).shifts s) (r : Fin n),
      Allocation hc x r s a.weights := by
  let D := band c x s hs
  let L := provided D hx
  have full := provided_full D hx
  obtain ⟨T,hT⟩ := Bands.exists_greedy (by omega : 1 ≤ n) L.priorityKey
  obtain ⟨W⟩ := L.construct hT
  have hfull := W.comparison hn hc unit ht hT
  have hskip := W.positive_part hn hc unit ht
  obtain ⟨localData⟩ := req full T hT W
  let a := localData.a.charges L localData.r localData.credit localData.tab
  let tab := localData.tab
  let gap := mergeGap c x K₀ D.u
  let F := Retention.net a.common gap a.fix tab.value
  obtain ⟨hi,he⟩ := tab.price a.common gap a.fix
  obtain ⟨raw⟩ := Grid.assemble_full W hn hc unit ht localData.r a localData.inc _ hfull hskip
    localData.adv localData.cov localData.ext localData.maj localData.comp.comparisons
  have bought : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Nonempty (SignedCoverInput c (Retention.term F z)) := by
    intro z hz h
    exact (localData.buy z hz h).buy hc ⟨hz.1.le,hz.2.le⟩
  refine ⟨⟨weights hc hx hs localData.r L.removals,tab.cuts,F,hi,
    fun _ _ h => tab.price_cont a.common gap a.fix h,bought,?_⟩,localData.r,
    allocate hc hx hs localData.r L.removals⟩
  unfold F
  rw [he]
  exact raw

end

#print axioms sweep
end Reservations.FundedSweep
