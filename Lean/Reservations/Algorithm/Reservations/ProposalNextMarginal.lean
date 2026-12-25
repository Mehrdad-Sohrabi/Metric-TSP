import Reservations.ProposalNextGridBound
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Accounting for the marginal decrease on the actual candidate set

Cap each factor at the distance from the heavy threshold to 0.356.
Only the total decrease in the marginal vector has to be paid. The
remaining loss is bounded at each candidate separately.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.HighGrid
open Access Finset
open scoped Classical
set_option maxHeartbeats 2700000
set_option maxRecDepth 6500

variable {U : Type*} {m e : ℝ} {S T : Finset U} {b μ : U → ℝ}

def numerator (S : Finset U) (b μ : U → ℝ) :=
  ∑ v ∈ S, μ v * max 0 (0.356-b v)

def debit (S : Finset U) (b μ : U → ℝ) :=
  ∑ v ∈ S, (b v - μ v)

theorem numerator_nn (b : U → ℝ) (hn : ∀ v ∈ S, 0 ≤ μ v) : 0 ≤ numerator S b μ :=
  sum_nonneg fun v hv => mul_nonneg (hn v hv) (le_max_left _ _)

theorem cap_lower (hm : m ≤ 0.7115) (hn : ∀ v ∈ S, 0 ≤ μ v)
    (hu : ∀ v ∈ S, μ v ≤ b v) (sub : T ⊆ S) (ht : ∀ v ∈ T, heavyCut m ≤ b v)
    (hl : ∀ v ∈ S \ T, b v ≤ heavyCut m) :
    gap m * (∑ v ∈ S \ T, b v) + heavyCut m * max 0 (0.356*(T.card:ℝ) - ∑ v ∈ T, b v) ≤
      numerator S b μ + gap m * debit S b μ := by
  have hh : 0 ≤ heavyCut m := le_trans (by norm_num) (le_max_left (0.20:ℝ) _)
  have hq : max 0 (0.356*(T.card:ℝ) - ∑ v ∈ T, b v) ≤
      ∑ v ∈ T, max 0 (0.356-b v) := by
    refine max_le (sum_nonneg fun _ _ => le_max_left _ _) ?_
    have h := sum_le_sum (s:=T) fun v _ => le_max_right (0:ℝ) (0.356-b v)
    rwa [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm (T.card:ℝ)] at h
  rw [numerator,debit,mul_sum,mul_sum,← sum_add_distrib]
  conv_rhs => rw [← sum_sdiff sub]
  refine add_le_add (sum_le_sum ?_) ((mul_le_mul_of_nonneg_left hq hh).trans ?_)
  · intro v hv
    have h := mul_le_mul_of_nonneg_left ((show gap m ≤ 0.356-b v from
      sub_le_sub_left (hl v hv) _).trans (le_max_right 0 _)) (hn v (mem_sdiff.mp hv).1)
    linarith only [h]
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  have h₁ : max 0 (0.356-b v) ≤ gap m :=
    max_le (gap_pos hm).le (sub_le_sub_left (ht v hv) _)
  have h₂ := mul_le_mul_of_nonneg_right (ht v hv) (le_max_left (0:ℝ) (0.356-b v))
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (hu v (sub hv)))]

end Reservations.Laminar.HeadSite.HighGrid
#print axioms Reservations.Laminar.HeadSite.HighGrid.cap_lower
