import Reservations.CloudJointDistant
import Reservations.CloudJointRegular
import Reservations.CloudJointExceptional
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Split the remaining rows into the two simultaneous comparisons
and the rows paid solely by their increase fees. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules
open Discount.Cutoff Spokes
set_option maxHeartbeats 2800000
set_option maxRecDepth 11500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}

theorem connector_allowance (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (hn : 2 ≤ n) (unit : lpCost c x = 1) :
    2.68 * connectorRoom W + 2 * (2.68 * connectorRoom W) ≤
      16.15 * tourRoom W + ∑ i, secondaryCredit W i := by
  let a (i : Fin L.m) : ℝ := if L.Principal i then 0 else W.balance i + W.unspent i
  have hn' : 0 ≤ ∑ i, a i := by
    apply sum_nonneg
    intro i _
    dsimp only [a]
    split
    · exact le_rfl
    exact share_nn hc hT W i
  have eq : (∑ i, secondaryCredit W i) = 14.55 * ∑ i, a i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [secondaryCredit,shareAt,a]
    split <;> simp
  rw [eq,show connectorRoom W = tourRoom W + ∑ i, a i from rfl]
  linarith only [hn',(offer_nn W).trans (offer_le_tourRoom W hc hn unit)]

theorem exceptional_distant (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay) :
    (∑ i ∈ (distant L pay univ).filter (exception L), pay i) ≤
      ∑ i, 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) := by
  have payR := sum_le_sum (s:=univ) fun R _ => exceptional_price hc hT full P R
  rw [sum_add_distrib,← L.by_region (fun R s => 0.062563 * R.price * (s.increase R:ℝ))] at payR
  have eq : (∑ R, ∑ i ∈ exceptional L pay R, pay i) =
      ∑ i ∈ (fragmented L pay univ).filter (exception L), pay i :=
    sum_fiberwise_of_maps_to (g:=L.site) (fun _ _ => mem_univ _) _
  rw [eq] at payR
  have nn : 0 ≤ ∑ R, used L pay R := by
    apply sum_nonneg
    intro R _
    rw [used]
    split
    · exact mul_nonneg (by norm_num) (d.positive _).le
    exact le_rfl
  refine le_trans ?_ ((le_add_of_nonneg_right nn).trans payR)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  · intro i hi _
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2.1.le

theorem regroup (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (hn : 2 ≤ n) (unit : lpCost c x = 1) (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay)
    (bridge : ∀ S ⊆ distant L pay univ, (∀ i ∈ S, Regular L i ∧ ¬ Triangle.Stayed L i) →
      (∑ i ∈ S, pay i) ≤ 2.68 * connectorRoom W)
    (closed : ∀ S ⊆ distant L pay univ, (∀ i ∈ S, Regular L i ∧ Triangle.Stayed L i) →
      (∑ i ∈ S, pay i) ≤ 2 * (2.68 * connectorRoom W)) :
    (∑ i ∈ distant L pay univ, pay i) ≤ 16.15 * tourRoom W + (∑ i, secondaryCredit W i) +
      ∑ i, 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) := by
  let D := distant L pay univ
  let A := D.filter (fun i => ¬exception L i)
  have sub (i) (hi : i ∈ A) : i ∈ D ∧ Regular L i :=
    ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have one := bridge (A.filter fun i => ¬ Triangle.Stayed L i)
    (fun i hi => (sub i (mem_filter.mp hi).1).1)
    (fun i hi => ⟨(sub i (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩)
  have two := closed (A.filter (Triangle.Stayed L))
    (fun i hi => (sub i (mem_filter.mp hi).1).1)
    (fun i hi => ⟨(sub i (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩)
  have bound := (add_le_add one two).trans (connector_allowance hc hT hn unit)
  rw [add_comm, sum_filter_add_sum_filter_not] at bound
  have total := add_le_add bound (exceptional_distant hc hT full P)
  rw [add_comm] at total
  exact (sum_filter_add_sum_filter_not D (exception L) pay) ▸ total

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.regroup
