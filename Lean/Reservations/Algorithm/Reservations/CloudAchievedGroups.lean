import Reservations.CloudJointGrouping
import Reservations.CloudAchievedBatch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Three simultaneous comparison prices for the non-focused sites.
The tests use only the chosen subsets and the declared LP prices. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules
open Discount.Cutoff Spokes
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 11500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}


def targetConnector (W : Realized L T) :=
  targetRoom W + ∑ i, if L.Principal i then 0 else W.balance i + W.unspent i

def nearSites (L : d.Schedules hx) (pay : Fin L.m → ℝ) :=
  (univ.filter fun i => 0 < pay i ∧ ¬Focused L i).filter fun i =>
    plainSplit L i ∨ ¬Separated L i

def regularSites (L : d.Schedules hx) (pay : Fin L.m → ℝ) :=
  (distant L pay univ).filter fun i => ¬exception L i

def markerCost (W : Realized L T) (pay : Fin L.m → ℝ) :=
  W.plan.oldPrice x (Windows.clipped d) + 1/2 - (∑ i ∈ nearSites L pay, pay i)/5.70

def bridgeCost (W : Realized L T) (pay : Fin L.m → ℝ) :=
  Batch.Network.priceCap W (∑ i ∈ (regularSites L pay).filter (fun i => ¬ Triangle.Stayed L i), pay i)

def spineCost (W : Realized L T) (pay : Fin L.m → ℝ) :=
  Batch.Network.priceCap W ((∑ i ∈ (regularSites L pay).filter (Triangle.Stayed L), pay i)/2)

theorem achieved_allowance (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (room : 0 ≤ targetRoom W) :
    2.68 * targetConnector W + 2 * (2.68 * targetConnector W) ≤
      16.15 * targetRoom W + ∑ i, secondaryCredit W i := by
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
  rw [eq,show targetConnector W = targetRoom W + ∑ i, a i from rfl]
  linarith only [hn',room]


theorem group_prices (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay)
    (near : uniform ≤ markerCost W pay)
    (cross : uniform ≤ bridgeCost W pay)
    (deep : uniform ≤ spineCost W pay) :
    (∑ i, pay i) + (∑ i, max 0 (-pay i)) ≤
      (∑ i, paidAt L pay i) + 21.85 * targetRoom W +
      (∑ i, 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ)) +
      ∑ i, secondaryCredit W i := by
  let D := distant L pay univ
  let A := D.filter (fun i => ¬exception L i)
  have m : (∑ i ∈ nearSites L pay, pay i) ≤ 5.70 * targetRoom W := by
    unfold markerCost at near
    rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 5.70)]
    unfold targetRoom
    linarith only [near]
  have room : 0 ≤ targetRoom W := by
    have nonneg : 0 ≤ ∑ i ∈ nearSites L pay, pay i :=
      sum_nonneg fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2.1.le
    linarith only [m,nonneg]
  have one : (∑ i ∈ A.filter (fun i => ¬ Triangle.Stayed L i), pay i) ≤ 2.68 * targetConnector W :=
    Batch.Network.price_bound W _ cross
  have half : (∑ i ∈ A.filter (Triangle.Stayed L), pay i)/2 ≤ 2.68 * targetConnector W :=
    Batch.Network.price_bound W _ deep
  have two : (∑ i ∈ A.filter (Triangle.Stayed L), pay i) ≤ 2 * (2.68 * targetConnector W) := by
    linarith only [half]
  have bound := (add_le_add one two).trans (achieved_allowance hc hT room)
  rw [add_comm, sum_filter_add_sum_filter_not] at bound
  have total := add_le_add bound (exceptional_distant hc hT full P)
  rw [add_comm] at total
  change (∑ i ∈ D.filter (exception L), pay i) +
    (∑ i ∈ D.filter (fun i => ¬exception L i), pay i) ≤ _ at total
  rw [sum_filter_add_sum_filter_not] at total
  let B := univ.filter fun i => 0 < pay i ∧ ¬Focused L i
  have eq : (∑ i, pay i) + (∑ i, max 0 (-pay i)) =
      (∑ i, paidAt L pay i) + ∑ i ∈ B, pay i := by
    unfold B
    rw [sum_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases pos : 0 < pay i
    · by_cases f : Focused L i <;>
        simp [paidAt,pos,f,pos.le,max_eq_right pos.le,max_eq_left (neg_nonpos.mpr pos.le)]
    simp [paidAt,pos,not_lt.mp pos,max_eq_left (not_lt.mp pos),max_eq_right (neg_nonneg.mpr (not_lt.mp pos))]
  have split : (∑ i ∈ nearSites L pay, pay i) + (∑ i ∈ D, pay i) = ∑ i ∈ B, pay i := by
    have dEq : D = B.filter (fun i => ¬(plainSplit L i ∨ ¬Separated L i)) := by
      ext i
      simp only [D,distant,fragmented,B,mem_filter,not_or,not_not,and_assoc]
    rw [dEq]
    exact sum_filter_add_sum_filter_not B (fun i => plainSplit L i ∨ ¬Separated L i) pay
  linarith only [split,eq,m,total]

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.group_prices
