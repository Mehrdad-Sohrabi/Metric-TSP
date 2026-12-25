import Reservations.HeadLocal

/-!
# Ordinary incoming-credit bound at a removed member

Section 8, equation 'head:ordinary'. It suffices to upper bound the
mass entering the cell by I. The result applies through excess 1/3
for I ≤ 2, and through every excess below 1/2 for I ≤ 1.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset
open scoped Classical

variable {I V : Type*} (D : Cell I V)

def off : ℝ := ∑ u ∈ D.rem \ D.large, D.b u

theorem off_nonneg : 0 ≤ D.off :=
  sum_nonneg fun _ hu => D.b_nn (mem_sdiff.mp hu).1

theorem off_bound : D.off ≤ D.debit := by
  refine le_trans ?_ (D.fee_subset (sdiff_subset (s := D.rem) (t := D.large)))
  exact sum_le_sum fun u hu =>
    (D.fee_small (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2).symm.le

theorem off_debit : (D.large.card : ℝ) - (2 + D.e) + D.off ≤ D.debit := by
  have h := D.away_cut D.large_sub
  have h' : ∑ v ∈ D.large, (1-D.b v) ≤ D.debit :=
    (sum_le_sum fun v hv => show 1 - D.b v ≤ D.fee v by
      rw [D.fee_large hv]
      exact le_max_right _ _).trans (D.fee_subset D.large_sub)
  rw [sum_sub_distrib] at h'
  simp only [sum_const, nsmul_eq_mul, mul_one] at h'
  unfold off
  linarith

theorem four_max (he : D.e < 1/2) : D.large.card ≤ 4 := by
  have h : (∑ _v ∈ D.large, (1/2 : ℝ)) ≤ 2 + D.e :=
    (sum_le_sum fun v hv => show 1/2 ≤ D.b v from (mem_filter.mp hv).2).trans
      ((sum_le_sum_of_subset_of_nonneg D.large_sub (fun _ hv _ => D.b_nn hv)).trans D.cut)
  simp only [sum_const,nsmul_eq_mul] at h
  have h5 : (D.large.card : ℝ) < 5 := by linarith
  have h5' : D.large.card < 5 := by exact_mod_cast h5
  omega

theorem total (incoming : ℝ) (hI : ∑ i ∈ D.live, D.mass i ≤ incoming) :
    D.loss + (∑ i ∈ D.live, D.kept i) ≤ incoming := by
  unfold loss
  rw [sum_sub_distrib,sub_add_cancel]
  exact (sum_le_sum D.row).trans hI

theorem compare_kept :
    D.loss ≤ ((D.large.card : ℝ) - 1) * (∑ i ∈ D.live, D.kept i) + D.off := by
  refine (D.away D.large_sub).trans (add_le_add ?_ le_rfl)
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h : ∑ v ∈ D.large, D.share i v ≤ ∑ _v ∈ D.large, D.kept i :=
    sum_le_sum fun v hv => D.keep i hi v (D.large_sub hv)
  simp only [sum_const,nsmul_eq_mul] at h
  linarith

/-- The two cases in 'head:ordinary', with slightly wider excess ranges. -/
theorem ordinary (incoming : ℝ) (hI : ∑ i ∈ D.live, D.mass i ≤ incoming)
    (h : (D.e ≤ 1/3 ∧ incoming ≤ 2) ∨ (D.e < 1/2 ∧ incoming ≤ 1)) :
    D.loss ≤ incoming/2 + D.debit/2 := by
  have hsum := D.total incoming hI
  have hsmall := D.off_bound
  have h0 := D.off_nonneg
  have h1 := D.compare_kept
  have h2 := D.off_debit
  have he : D.e < 1/2 := h.elim (fun h => by linarith [h.1]) And.left
  have h4 := D.four_max he
  rcases show D.large.card ≤ 1 ∨ D.large.card = 2 ∨ D.large.card = 3 ∨ D.large.card = 4 by
    omega with hk|hk|hk|hk
  · have hp : 0 ≤ ∑ i ∈ D.live, D.kept i := sum_nonneg D.keep_nn
    linarith [D.small hk]
  · rw [hk] at h1
    norm_num at h1
    linarith
  · rw [hk] at h1 h2
    norm_num at h1 h2
    rcases h with ⟨he',hi⟩|⟨he',hi⟩ <;> linarith
  · rw [hk] at h1 h2
    norm_num at h1 h2
    rcases h with ⟨he',hi⟩|⟨he',hi⟩ <;> linarith

end Reservations.Laminar.HeadTripod.Cell
