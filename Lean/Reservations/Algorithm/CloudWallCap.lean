import Reservations.CloudAchievedGroups
import Reservations.CloudJointCore
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Site prices from the schedule alone

A deterministic joint program can be run with these prices before the
directional amounts in the proof of the physical comparison are chosen.
The same output tours meet the required comparison for every admissible
choice of those amounts. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules
open Discount.Cutoff Spokes
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
    {pay high : Fin L.m → ℝ}

def capDue (W : Realized L T) (i : Fin L.m) :=
  if pendingSite W i then max 0 (L.price i * farRemainder L i - 19.66 * W.balance i)
  else 0

theorem capDue_pos (W : Realized L T) (i : Fin L.m) :
    0 < capDue W i ↔ pendingSite W i ∧ 19.66 * W.balance i < L.price i * farRemainder L i := by
  rw [capDue]
  split <;> simp [*,lt_max_iff,sub_pos]

theorem prices_capDue (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T) :
    Prices W (capDue W) := by
  refine ⟨fun i h => ((capDue_pos W i).mp h).1,?_⟩
  intro i h
  obtain ⟨pend,lt⟩ := (capDue_pos W i).mp h
  obtain ⟨_,_,far,_,tall,small⟩ := pend
  have eq : capDue W i = L.price i * farRemainder L i - 19.66 * W.balance i := by
    rw [capDue,ite_eq_left ((capDue_pos W i).mp h).1,max_eq_right (sub_pos.mpr lt).le]
  exact ⟨⟨far,tall,small,by linarith only [eq,W.balance_nonneg hc hT i]⟩,eq.le⟩

theorem le_capDue (h : Prices W pay) : pay ≤ capDue W := by
  intro i
  by_cases hp : 0 < pay i
  · rw [capDue,ite_eq_left (h.pending i hp)]
    exact le_max_of_le_right (h.tight i hp).2
  exact le_trans (le_of_not_gt hp) (by rw [capDue]; split; exact le_max_left _ _; exact le_rfl)

theorem markerCost_antitone (W : Realized L T) (h : pay ≤ high) :
    markerCost W high ≤ markerCost W pay := by
  unfold markerCost
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (sum_le_sum (s:=nearSites L pay) (fun i _ => h i)).trans
  apply sum_le_sum_of_subset_of_nonneg
  · simp only [nearSites,subset_iff,mem_filter]
    rintro i ⟨⟨hi,p,nf⟩,rest⟩
    exact ⟨⟨hi,p.trans_le (h i),nf⟩,rest⟩
  exact fun i hi _ => (mem_filter.mp (mem_filter.mp hi).1).2.1.le

theorem regular_sum_le (L : d.Schedules hx) {pay high : Fin L.m → ℝ} (h : pay ≤ high)
    (test : Fin L.m → Prop) [DecidablePred test] :
    (∑ i ∈ (regularSites L pay).filter test, pay i) ≤
    ∑ i ∈ (regularSites L high).filter test, high i := by
  apply (sum_le_sum (s:=(regularSites L pay).filter test) (fun i _ => h i)).trans
  apply sum_le_sum_of_subset_of_nonneg
  · simp only [regularSites,distant,fragmented,subset_iff,mem_filter]
    rintro i ⟨⟨⟨⟨⟨hi,p,nf⟩,a⟩,b⟩,c⟩,e⟩
    exact ⟨⟨⟨⟨⟨hi,p.trans_le (h i),nf⟩,a⟩,b⟩,c⟩,e⟩
  intro i hi _
  simp only [regularSites,distant,fragmented,mem_filter] at hi
  exact hi.1.1.1.1.2.1.le

theorem bridgeCost_antitone (W : Realized L T) (h : pay ≤ high) :
    bridgeCost W high ≤ bridgeCost W pay := by
  unfold bridgeCost Batch.Network.priceCap
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (regular_sum_le L h (fun i => ¬ Triangle.Stayed L i)) (by norm_num)) _

theorem spineCost_antitone (W : Realized L T) (h : pay ≤ high) :
    spineCost W high ≤ spineCost W pay := by
  unfold spineCost Batch.Network.priceCap
  exact sub_le_sub_left (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (regular_sum_le L h (Triangle.Stayed L)) (by norm_num)) (by norm_num)) _

theorem mateTest_antitone (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
    (h : pay ≤ high) (H D : ℝ) :
    mateTest W hc rx high H D ≤ mateTest W hc rx pay H D := by
  have paid : (∑ i, paidAt L pay i) ≤ ∑ i, paidAt L high i := by
    refine sum_le_sum fun i _ => ?_
    rw [paidAt,paidAt]
    split
    · exact max_le_max le_rfl (h i)
    exact le_rfl
  have cmp : credit L pay ≤ credit L high := by
    linarith only [credit_eq L pay,credit_eq L high,paid]
  unfold mateTest
  apply sub_le_sub_left
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num))
  apply sub_le_sub_left
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left cmp _) (by norm_num)) le_rfl

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.prices_capDue
#print axioms Reservations.Manuscript.Sparse.Shore.le_capDue
#print axioms Reservations.Manuscript.Sparse.Shore.mateTest_antitone
#print axioms Reservations.Manuscript.Sparse.Shore.markerCost_antitone
#print axioms Reservations.Manuscript.Sparse.Shore.bridgeCost_antitone
#print axioms Reservations.Manuscript.Sparse.Shore.spineCost_antitone
