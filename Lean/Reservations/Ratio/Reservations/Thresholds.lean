import Reservations.Retention

/-!
# Finite retention thresholds

A signed list of changes may contain arbitrary increases and decreases.
Only the value on the open intervals will be used for purchasing a cover.
The integral is reduced to a finite sum without measurability hypotheses.
-/
noncomputable section
namespace Reservations.Retention
open MeasureTheory Set Column Filter Topology
set_option maxHeartbeats 1600000

structure Table where
  cuts : Finset ℝ
  bounded : ∀ q ∈ cuts, q ∈ Icc (0:ℝ) 1
  finalValue : ℝ
  charge : ℝ → ℝ

namespace Table
variable (a : Table)

def part (q : ℝ) := (Iic q).indicator (fun _ => a.charge q)
def value (z : ℝ) := a.finalValue + ∑ q ∈ a.cuts, a.part q z
def average := a.finalValue + ∑ q ∈ a.cuts, q * a.charge q

theorem part_int (q : ℝ) : IntervalIntegrable (a.part q) volume 0 1 := by
  have h : IntervalIntegrable (fun _ : ℝ => a.charge q) volume 0 1 := intervalIntegrable_const
  exact ⟨h.1.indicator measurableSet_Iic,h.2.indicator measurableSet_Iic⟩

theorem sum_int : IntervalIntegrable (fun z => ∑ q ∈ a.cuts, a.part q z) volume 0 1 := by
  have he : (fun z => ∑ q ∈ a.cuts, a.part q z) = ∑ q ∈ a.cuts, a.part q := by
    funext z
    rw [Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum a.cuts fun q _ => a.part_int q

theorem integrable : IntervalIntegrable a.value volume 0 1 := by
  have h : IntervalIntegrable (fun _ : ℝ => a.finalValue) volume 0 1 := intervalIntegrable_const
  exact h.add a.sum_int

theorem integral : (∫ z in (0:ℝ)..1, a.value z) = a.average := by
  have h : IntervalIntegrable (fun _ : ℝ => a.finalValue) volume 0 1 := intervalIntegrable_const
  unfold value average
  rw [intervalIntegral.integral_add h a.sum_int,intervalIntegral.integral_const,
    intervalIntegral.integral_finsetSum (f := a.part) (fun q _ => a.part_int q),sub_zero,one_smul]
  refine congrArg _ (Finset.sum_congr rfl fun q hq => ?_)
  change (∫ z in (0:ℝ)..1, Set.indicator {x | x ≤ q} (fun _ => a.charge q) z) = _
  rw [intervalIntegral.integral_indicator (a.bounded q hq), intervalIntegral.integral_const,
    sub_zero,smul_eq_mul]

theorem continuous {z : ℝ} (hz : z ∉ a.cuts) : ContinuousAt a.value z := by
  have hh : ∀ᶠ t in 𝓝 z, ∀ q ∈ a.cuts, a.part q z = a.part q t := by
    refine (Filter.eventually_all_finset a.cuts).mpr fun q hq => ?_
    have ne : z ≠ q := fun e => hz (e ▸ hq)
    rcases ne.lt_or_gt with lt|gt
    · filter_upwards [gt_mem_nhds lt] with t ht
      simp [part,Set.indicator_of_mem,lt.le,(show t < q from ht).le]
    · filter_upwards [lt_mem_nhds gt] with t ht
      simp [part,Set.indicator_of_notMem,gt.not_ge,(show q < t from ht).not_ge]
  apply (continuousAt_const (y := a.value z)).congr
  filter_upwards [hh] with t ht
  exact congrArg (a.finalValue + ·) (Finset.sum_congr rfl ht)

theorem price (F gap fix : ℝ) :
    IntervalIntegrable (net F gap fix a.value) volume 0 1 ∧
    (∫ z in (0:ℝ)..1, net F gap fix a.value z) =
       F+(gamma:ℝ)*a.average-((b:ℝ)/t)*(gap+fix) := by
  have h₁ : IntervalIntegrable (fun _ : ℝ => F) volume 0 1 := intervalIntegrable_const
  have h₂ := a.integrable.const_mul (gamma:ℝ)
  have h₃ : IntervalIntegrable (fun _ : ℝ => ((b:ℝ)/t)*(gap+fix)) volume 0 1 :=
    intervalIntegrable_const
  refine ⟨(h₁.add h₂).sub h₃,?_⟩
  unfold net
  rw [intervalIntegral.integral_sub (h₁.add h₂) h₃,intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,a.integral,sub_zero,one_smul,one_smul]

theorem price_cont (F gap fix : ℝ) {z : ℝ} (hz : z ∉ a.cuts) :
    ContinuousAt (net F gap fix a.value) z :=
  (continuousAt_const.add (continuousAt_const.mul (a.continuous hz))).sub continuousAt_const

end Table
end Reservations.Retention
