import Reservations.SpokeAdvanceLedger
import Reservations.SpokeAdvancePaySelected
import Reservations.SpokeAdvanceFinalPath
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Count a possible split once across a whole region. The auxiliary
edges in this proof are used only in a comparison of graph ranks.
The physical plan and its omitted labels are unchanged. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.FinalRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
open Bands.Residual
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (W : Realized L T)

def regionalCount (j : ℤ) :=
  ((usedAt (A j) hh).card + ∑ R ∈ regions A hh j, splits A hh j R) - hitCount J A hh j

local notation "Δ" => PriorityRefund.finals J A hh hT W

theorem fee_regional_premium :
    feeBound J A hh hc hT W + unusedToll J A hh hc hT W ≤
      ∑ j ∈ J, Windows.floorPrice d j * h * (∑ R ∈ regions A hh j, splits A hh j R : ℕ) :=
  fee_premium J A hh hc hT W (regional_rank J A hh hT W)

theorem fee_regional :
    feeBound J A hh hc hT W ≤
      ∑ j ∈ J, ceiling d j h * min (finalCount J A hh T j) (regionalCount J A hh j) := by
  apply fee_of_count J A hh hc hT W
  intro j
  have old := count J A hh hT W j
  have new := regional_rank J A hh hT W j
  change _ ≤ (Δ j).card + (usedAt (A j) hh).card + _ at new
  unfold regionalCount
  unfold shortCount at old ⊢
  omega


def splitRate (J : Finset ℤ) (A : ∀ j, Board L j) :=
  (∑ j ∈ J, Windows.floorPrice d j *
    ∑ R ∈ (A j).P.sites.image L.site,
      ∑ s ∈ (L.localPlan R).steps, (s.increase R : ℝ)) -
  (∑ j ∈ J, Windows.floorPrice d j *
    ∑ i ∈ (A j).P.sites, max 0 (((L.step i).increase (L.site i) : ℝ) - 1))

local notation "μ" => Windows.floorPrice d

/-- The full selected-site toll pays for all but one split at each
selected step, even when the site happens not to be represented. -/
theorem toll_split :
    h * (∑ j ∈ J, μ j *
      ∑ i ∈ (A j).P.sites, max 0 (((L.step i).increase (L.site i) : ℝ) - 1)) ≤
      unusedToll J A hh hc hT W := by
  rw [unusedToll,le_sub_iff_add_le,group_used,mul_sum,←sum_add_distrib]
  change _ ≤ ∑ j : ↥J, μ j.val * (bundle J A hh hc hT j).row.charges
  rw [←sum_coe_sort J (fun j => h * (μ j *
    ∑ i ∈ (A j).P.sites, max 0 (((L.step i).increase (L.site i) : ℝ) - 1)) +
    ∑ i ∈ usedAt (A j) hh, forfeited W i)]
  refine sum_le_sum fun j _ => ?_
  rw [Rows.charges,(bundle J A hh hc hT j).sites]
  have bound : (∑ i ∈ usedAt (A j) hh, forfeited W i) ≤
      μ j * ∑ i ∈ (A j).P.sites, ((L.trial i).z + Bands.ratio) := by
    rw [mul_sum]
    refine le_trans (b:=∑ i ∈ usedAt (A j) hh, μ j * ((L.trial i).z + Bands.ratio))
      (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (selected A hh j) ?_)
    · intro i hi
      have cost := mate_saves W i
      rw [unitAt,used_level A hh hi] at cost
      exact cost
    exact fun i _ _ => mul_nonneg (Windows.floor_pos d _).le
      (add_nonneg (L.nonnegative i).1 (by norm_num [Bands.ratio,Column.ds,Column.u,Column.rho]))
  unfold Rows.toll
  rw [sum_add_distrib,←mul_sum]
  linarith only [bound]

/-- This coefficient is independent of the price cell. -/
theorem fee_rate : feeBound J A hh hc hT W ≤ h * splitRate J A := by
  rw [splitRate,mul_sub,le_sub_iff_add_le]
  refine (add_le_add le_rfl (toll_split J A hh hc hT W)).trans
    ((fee_regional_premium J A hh hc hT W).trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_assoc,mul_comm h (μ j)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Windows.floor_pos d _).le hh.1.le)
  rw [Nat.cast_sum]
  refine le_trans (b:=∑ R ∈ regions A hh j, ∑ s ∈ (L.localPlan R).steps, (s.increase R : ℝ))
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (image_subset_image (selected A hh j)) ?_)
  · intro R _
    exact_mod_cast splits_le A hh j R
  exact fun R _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _

end Reservations.Assembly.Discount.Cutoff.FinalRefund
#print axioms Reservations.Assembly.Discount.Cutoff.FinalRefund.fee_regional
#print axioms Reservations.Assembly.Discount.Cutoff.FinalRefund.fee_regional_premium
#print axioms Reservations.Assembly.Discount.Cutoff.FinalRefund.fee_rate
