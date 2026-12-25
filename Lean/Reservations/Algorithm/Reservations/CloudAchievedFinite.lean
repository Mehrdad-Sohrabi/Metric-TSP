import Reservations.CloudAchievedPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Finite upper bounds on the cost of the selected tour. On each open
threshold interval use the right limit at its left end. The table may
have signed jumps, and no cost estimate at a discontinuity is needed. -/
noncomputable section
namespace Reservations.Retention.Table
open TSPGap RecursiveTSP Column Analysis MeasureTheory Set Filter Topology Classical
set_option maxHeartbeats 1900000
variable (a : Table)

def rightValue (l : ℝ) : ℝ := a.finalValue + ∑ q ∈ a.cuts, if l < q then a.charge q else 0

def rightPrice (F gap fix l : ℝ) :=
  term (net F gap fix a.rightValue) l + (debit:ℝ)

def starts : Finset ℝ := insert 0 (a.cuts.filter fun q => q < 1)

theorem starts_card : a.starts.card ≤ a.cuts.card + 1 := by
  exact (Finset.card_insert_le ..).trans
    (Nat.add_le_add_right (Finset.card_filter_le ..) 1)

theorem at_left {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    ∃ l ∈ a.starts, l ∈ Icc (0:ℝ) 1 ∧ l < z ∧ a.rightValue l = a.value z := by
  let B := a.starts.filter fun q => q < z
  have hzero : (0:ℝ) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,hz.1⟩
  let l := B.max' ⟨0,hzero⟩
  have hl : l ∈ B := B.max'_mem _
  obtain ⟨hs,lt⟩ := Finset.mem_filter.mp hl
  refine ⟨l,hs,⟨Finset.le_max' _ 0 hzero,lt.le.trans hz.2.le⟩,lt,?_⟩
  unfold rightValue value
  refine congrArg (a.finalValue + ·) (Finset.sum_congr rfl fun q hq => ?_)
  rcases le_or_gt z q with h|h
  · rw [ite_eq_left (lt.trans_le h),part,Set.indicator_of_mem (show z ∈ Iic q from h)]
  · have key : q ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq,h.trans hz.2⟩),h⟩
    have le : q ≤ l := Finset.le_max' _ _ key
    rw [ite_eq_right le.not_gt,part,Set.indicator_of_notMem (show z ∉ Iic q from h.not_ge)]

theorem rightPrice_le (F gap fix : ℝ) {z l : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (hl : l ∈ Icc (0:ℝ) 1) (le : l ≤ z) (eq : a.rightValue l = a.value z) :
    a.rightPrice F gap fix l ≤ term (net F gap fix a.value) z + (debit:ℝ) := by
  have h : retention (h0:ℝ) l ≤ retention (h0:ℝ) z := by
    unfold retention
    rw [div_le_div_iff₀ (retention_pos hl) (retention_pos (Ioo_subset_Icc_self hz))]
    have h0' : 0 ≤ (h0:ℝ) := by norm_num [h0]
    linear_combination mul_le_mul_of_nonneg_left le h0'
  have hp : 0 ≤ 2*(p:ℝ) := by norm_num [p]
  unfold rightPrice term net
  rw [eq]
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hp)) le_rfl) le_rfl

theorem finite_mean {F gap fix β : ℝ}
    (offers : ∀ l ∈ a.starts, β ≤ a.rightPrice F gap fix l) :
    β ≤ meanBudget (F+(gamma:ℝ)*a.average-((b:ℝ)/t)*(gap+fix)) + (debit:ℝ) := by
  obtain ⟨int,price⟩ := a.price F gap fix
  obtain ⟨hi,he⟩ := term_mean int
  rw [← price,← he,← sub_le_iff_le_add]
  refine mean a.cuts hi ?_ ?_
  · intro z hz hne
    exact (continuousAt_const.add (continuousAt_const.mul
      (retention_cont (Ioo_subset_Icc_self hz)))).add (continuousAt_const.mul
        (a.price_cont F gap fix hne))
  · intro z hz _
    obtain ⟨l,mem,hl,lt,eq⟩ := a.at_left hz
    exact sub_le_iff_le_add.mpr ((offers l mem).trans (a.rightPrice_le F gap fix hz hl lt.le eq))

end Reservations.Retention.Table
#print axioms Reservations.Retention.Table.finite_mean
