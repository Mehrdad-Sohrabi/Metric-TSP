import Reservations.ScanMatrix

/-! # Exhaustion of earlier labels at the moment of a positive purchase -/
noncomputable section
namespace Reservations.Heads.Scan
open Finset Classical
set_option maxHeartbeats 1500000
variable {T X B : Type} [LinearOrder T] [Fintype T] (S : Scan T X B)

theorem through_before (p : B → Prop) {u t : T} (h : u < t) :
    S.through S.buy u p ≤ S.before S.buy t p := by
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ≤ u
  · simp [hi,hi.trans_lt h]
  simp [hi,ite_nonneg (S.nonneg i) (le_refl 0)]

theorem through_mono (p : B → Prop) {u t : T} (h : u ≤ t) :
    S.through S.buy u p ≤ S.through S.buy t p := by
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ≤ u
  · simp [hi,hi.trans h]
  simp [hi,ite_nonneg (S.nonneg i) (le_refl 0)]

theorem earlier {u t : T} (h : u < t) (hr : S.row u = S.row t)
    (pay : 0 < S.buy t) :
    S.capacity (S.atom u) ≤ S.through S.buy t (· = S.atom u) := by
  rcases S.alternative u with top|done
  · rw [hr] at top
    have hs := S.stop pay
    rw [S.increment (S.hit t)] at hs
    linarith only [top,hs,pay,S.through_before (S.enters (S.row t)) h]
  exact done.trans (S.through_mono _ h.le)

variable [Fintype B]

theorem upto (p : B → Prop) (t : T) :
    S.through S.buy t p =
      ∑ b, if p b then S.through S.buy t (· = b) else 0 := by
  unfold through
  simp only [ite_sum_zero]
  rw [sum_comm (s := (univ : Finset B))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single (S.atom u)]
  · by_cases h : u ≤ t <;> simp [h]
  · intro b _ ne
    simp [Ne.symm ne]
  · simp

theorem earlier_sum {t : T} (pay : 0 < S.buy t) (labels : Finset B) (p : B → Prop)
    (all : ∀ b ∈ labels, p b ∧ ∃ u, u < t ∧ S.row u = S.row t ∧ S.atom u = b) :
    (∑ b ∈ labels, S.capacity b) ≤ S.through S.buy t p := by
  rw [S.upto]
  refine (le_trans (b := ∑ b ∈ labels, if p b then S.through S.buy t (· = b) else 0) ?_ ?_)
  · refine sum_le_sum fun b hb => ?_
    obtain ⟨h,u,lt,hr,rfl⟩ := all b hb
    rw [ite_eq_left h]
    exact S.earlier lt hr pay
  · refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => ?_
    split
    · refine sum_nonneg fun i _ => ?_
      split <;> first | exact le_rfl | exact S.nonneg _
    exact le_rfl

end Reservations.Heads.Scan
