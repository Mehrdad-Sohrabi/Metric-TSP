import Reservations.HeadT1Mean
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Integrate the tail cap or the replacement constant, using the
same threshold for every label. -/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

theorem discount_integral {n : ℕ} (x : Edge n → ℝ) (r : Fin n) (f ℓ : ℝ → ℝ)
    (hℓ : IntervalIntegrable ℓ MeasureTheory.volume 0 1) (S : Finset (Finset (Cities n)))
    (σ : Finset (Cities n) → ℝ) (hσ : ∀ U, 0 ≤ σ U)
    (disc : Finset (Cities n) → Option ℝ) (nn : ∀ U a, disc U = some a → 0 ≤ a)
    (hf : ∀ z ∈ Set.Ioo (0:ℝ) 1,
      f z ≤ ℓ z + ∑ U ∈ S, σ U * max 0 ((disc U).getD (PrimaryFlow.Program.volumeCap x r z U))) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
      (∀ z ∈ Set.Ioo (0:ℝ) 1, f z ≤ g z) ∧
      (∫ z in (0:ℝ)..1, g z) ≤
        (∫ z in (0:ℝ)..1, ℓ z) + ∑ U ∈ S, σ U * (disc U).getD (HeadT1.restore (cutSum (splitPoint x r) U - 2)) := by
  have hsumint : ∀ U ∈ S, IntervalIntegrable
      (fun z => σ U * max 0 ((disc U).getD (PrimaryFlow.Program.volumeCap x r z U))) MeasureTheory.volume 0 1 :=
    by
      intro U _
      apply IntervalIntegrable.const_mul
      cases h : disc U with
      | none => exact capPos_integrable x r U
      | some a => exact intervalIntegrable_const
  have hsum : IntervalIntegrable (fun z => ∑ U ∈ S,
      σ U * max 0 ((disc U).getD (PrimaryFlow.Program.volumeCap x r z U))) MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum S hsumint
    convert this using 1
    funext z
    simp [Finset.sum_apply]
  refine ⟨fun z => ℓ z + ∑ U ∈ S, σ U * max 0 ((disc U).getD (PrimaryFlow.Program.volumeCap x r z U)),
    hℓ.add hsum,hf,?_⟩
  have e1 : (∫ z in (0:ℝ)..1, ℓ z + ∑ U ∈ S, σ U * max 0 ((disc U).getD (PrimaryFlow.Program.volumeCap x r z U))) =
      (∫ z in (0:ℝ)..1, ℓ z) + ∫ z in (0:ℝ)..1, ∑ U ∈ S,
        σ U * max 0 ((disc U).getD (PrimaryFlow.Program.volumeCap x r z U)) :=
    intervalIntegral.integral_add hℓ hsum
  have e2 : (∫ z in (0:ℝ)..1, ∑ U ∈ S, σ U * max 0 ((disc U).getD (PrimaryFlow.Program.volumeCap x r z U))) =
      ∑ U ∈ S, ∫ z in (0:ℝ)..1, σ U * max 0 ((disc U).getD (PrimaryFlow.Program.volumeCap x r z U)) :=
    intervalIntegral.integral_finsetSum hsumint
  have e3 : (∑ U ∈ S, ∫ z in (0:ℝ)..1, σ U * max 0 ((disc U).getD (PrimaryFlow.Program.volumeCap x r z U))) =
      ∑ U ∈ S, σ U * ∫ z in (0:ℝ)..1, max 0 ((disc U).getD (PrimaryFlow.Program.volumeCap x r z U)) :=
    sum_congr rfl fun U _ => intervalIntegral.integral_const_mul _ _
  rw [e1,e2,e3]
  refine add_le_add le_rfl (sum_le_sum fun U _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (hσ U)
  cases h : disc U with
  | none => exact HeadT1.cap_integral x r U
  | some a =>
    simp only [Option.getD_some,max_eq_right (nn _ _ h),intervalIntegral.integral_const,sub_zero,one_smul,le_refl]

end Reservations.Laminar
#print axioms Reservations.Laminar.discount_integral
