import Reservations.RestoreScan
import Reservations.WallRestoration

/-! # From ordered purchases to multiplicities of the actual LP columns -/
noncomputable section
namespace Reservations.Heads.Scan
open Finset Matrix Classical
set_option maxHeartbeats 1500000
variable {T X B C : Type} [LinearOrder T] [Fintype T] [Fintype C]
    (S : Scan T X B) (col : B → C)

def issue (j : C) := S.total S.buy (fun b => col b = j)

omit [Fintype C] in
theorem issue_nn : 0 ≤ S.issue col := by
  intro j
  refine sum_nonneg fun t _ => ?_
  split <;> first | exact S.nonneg _ | exact le_rfl

theorem amount (cost : C → ℝ) :
    cost ⬝ᵥ S.issue col = ∑ t, cost (col (S.atom t))*S.buy t := by
  unfold dotProduct issue total
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by simp [mul_ite]

theorem contribution (M : Matrix X C ℝ)
    (eq : ∀ i b, M i (col b) = if S.enters i b then (1:ℝ) else 0) (i : X) :
    (M *ᵥ S.issue col) i = S.total S.buy (S.enters i) := by
  rw [mulVec,S.amount col (M i)]
  simp [eq,ite_mul,total]

theorem through_price {A : Type} [Fintype A]
    (cost : C → ℝ) (unit : A → ℝ) (group : B → A)
    (cap : ∀ t, 0 < S.buy t → cost (col (S.atom t)) ≤ unit (group (S.atom t))) :
    cost ⬝ᵥ S.issue col ≤ ∑ a, unit a * S.total S.buy (fun b => group b = a) := by
  rw [S.amount]
  simp only [total,mul_sum]
  rw [sum_comm (s := (univ : Finset A))]
  refine sum_le_sum fun t _ => ?_
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  by_cases h : 0 < S.buy t
  · exact mul_le_mul_of_nonneg_right (cap t h) h.le
  simp [le_antisymm (le_of_not_gt h) (S.nonneg t)]

variable [Fintype B]
theorem restore (i : X) (eligible : Finset B) (listed : ∀ b ∈ eligible,
    ∃ t, S.row t = i ∧ S.atom t = b) :
    min (1-S.initial i) (∑ b ∈ eligible, S.capacity b) ≤ S.total S.buy (S.enters i) := by
  by_cases h : 1 ≤ S.filled i
  · unfold filled at h
    exact (min_le_left _ _).trans (by linarith only [h])
  rw [S.count]
  apply (min_le_right _ _).trans
  apply le_trans (b := ∑ b ∈ eligible, if S.enters i b then S.total S.buy (· = b) else 0)
  · refine sum_le_sum fun b hb => ?_
    obtain ⟨t,ht,rfl⟩ := listed b hb
    rw [ite_eq_left (ht ▸ S.hit t),S.exhausted (lt_of_not_ge h) ht]
  · refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => ?_
    split
    · refine sum_nonneg fun t _ => ?_
      split <;> first | exact le_rfl | exact S.nonneg _
    exact le_rfl

end Reservations.Heads.Scan
