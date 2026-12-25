import Reservations.BirthBalance

/-! Keep the actual arrival price at every merge, along with returns
from members whose birth price was zero. -/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP.Price Column
variable {n : ℕ} {c x : Vec n} (hc : IsMetric c) (d : Bands c x)

def firstReturns (f : Piece n → ℝ) :=
  ∑ U ∈ (members c).filter (fun U => birth hc d.u U = 0), arrival hc d.u U * f U

theorem firstReturns_nonneg {f : Piece n → ℝ} (h : ∀ U, 0 ≤ f U) :
    0 ≤ firstReturns hc d f :=
  sum_nonneg fun U hu =>
    mul_nonneg (prices_nn hc (shift_ok d) (mem_filter.mp hu).1).1 (h U)

theorem split_arrivals (f : Piece n → ℝ) (root : f univ = 0) :
    (∑ U ∈ members c, arrival hc d.u U * f U) =
    firstReturns hc d f + ∑ R : d.Region, arrival hc d.u R.P * f R.P := by
  let A := univ.filter fun R : d.Region => R.P ≠ univ
  have hA : A.image Bands.Region.P =
      (members c).filter (fun U => ¬ birth hc d.u U = 0) := by
    ext U
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨P,hp,rfl⟩
      obtain ⟨hu,hb⟩ := region_birth hc P (mem_filter.mp hp).2
      exact ⟨hu,by rw [hb]; exact (d.positive P.level).ne'⟩
    rintro ⟨hu,hb⟩
    obtain ⟨P,rfl⟩ := positive_birth hc hu
      (lt_of_le_of_ne (prices_nn hc (shift_ok d) hu).2.1 (Ne.symm hb))
    exact ⟨P,mem_filter.mpr ⟨mem_univ _,(member_info hu).2⟩,rfl⟩
  rw [← sum_filter_add_sum_filter_not (members c) (fun U => birth hc d.u U = 0),← hA,
    sum_image Bands.Region.P_injective.injOn]
  refine congrArg (firstReturns hc d f + ·) (sum_subset (subset_univ A) ?_)
  intro P _ hp
  have e : P.P = univ := by simpa [A] using hp
  rw [e,root,mul_zero]

theorem merge_return {f : Piece n → ℝ} (h : ∀ U, 0 ≤ f U) (root : f univ = 0)
    (P : d.Region) : P.price * ((mu:ℝ) * f P.P) ≤ arrival hc d.u P.P * f P.P := by
  by_cases hr : P.P = univ
  · simp only [hr,root,mul_zero,le_refl]
  obtain ⟨hu,hb⟩ := region_birth hc P hr
  have g := (prices_nn hc (shift_ok d) hu).2.2.1
  rw [skipped,le_div_iff₀ (show 0 < (rho:ℝ) by norm_num [rho]),zero_mul,hb] at g
  rw [← mul_assoc,mul_comm P.price]
  exact mul_le_mul_of_nonneg_right (sub_nonneg.mp g) (h _)

end Reservations.Grid
#print axioms Reservations.Grid.split_arrivals
#print axioms Reservations.Grid.merge_return
