import Reservations.PairLocal

/-!
# High tree edges, Section 3
A whole-forest rank calculation avoids induction on the changing number
of connected components. Endpoints account for their excess once, and
all remaining low edges are billed to their unique removal stage.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price

set_option maxHeartbeats 1200000

/-- Three aggregated cases suffice. With no secondary purchases an absent
W link frees at least one unit of capacity. With one, the possible extra
mass b is covered either by the mate slack or the exceptional indicator.
With two or more, use 2b ≤ 1. -/
theorem low_arithmetic {U W z X b L F a w p t : ℝ} {k j : ℕ}
    (hu : 1 ≤ U) (hw : 1 ≤ W) (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hz : z = 1-X-b)
    (ht : L ≤ (if a < t then X else 0) + F)
    (hall : F ≤ U+W+2*b)
    (h0 : j = 0 → F ≤ (if p < t then U else 0) + (if w < t then W else 0))
    (h1 : j ≤ 1 → t ≤ w → F ≤ U+W+(if p < t then b else 0))
    (hc : (if a < t then 1 else 0) + (if w < t then 1 else 0) + j ≤ k) :
    L ≤ (k : ℝ) + (U+W-1) + (if p < t ∧ t ≤ min a w then 1 else 0) -
      (if a < t then z else 0) := by
  have hk : (if a < t then (1:ℝ) else 0) + (if w < t then 1 else 0) + j ≤ (k : ℝ) := by
    exact_mod_cast hc
  have hη : (0:ℝ) ≤ (if p < t ∧ t ≤ min a w then 1 else 0) := by split <;> norm_num
  by_cases hj : j = 0
  · have h := h0 hj
    rw [hj,Nat.cast_zero] at hk
    have ha : (if p < t then U else 0) ≤ U := by split <;> linarith only [hu]
    have hv : (if w < t then W else 0) ≤ W-1+(if w < t then 1 else 0) := by
      split <;> linarith only [hw]
    by_cases h' : a < t
    · rw [ite_eq_left h'] at ht hk ⊢
      linarith only [ht,hk,h,ha,hv,hη,hz,hb]
    · rw [ite_eq_right h'] at ht hk ⊢
      linarith only [ht,hk,h,ha,hv,hη]
  by_cases hm : j = 1 ∧ t ≤ w
  · have h := h1 hm.1.le hm.2
    rw [hm.1,Nat.cast_one,ite_eq_right hm.2.not_gt] at hk
    by_cases h' : a < t
    · have hh : (if p < t then b else 0) ≤ b := by split <;> linarith only [hb]
      rw [ite_eq_left h'] at ht hk ⊢
      linarith only [ht,hk,h,hh,hη,hz]
    · rw [ite_eq_right h'] at ht hk ⊢
      have hmin := le_min (le_of_not_gt h') hm.2
      simp only [hmin,and_true]
      split_ifs at h ⊢ <;> linarith only [h,ht,hk,hb']
  have h₂ : (2:ℝ) ≤ (if w < t then 1 else 0) + j := by
    have h : 2 ≤ (if w < t then 1 else 0) + j := by
      split
      · omega
      · rename_i hw'
        have hne : j ≠ 1 := fun e => hm ⟨e,le_of_not_gt hw'⟩
        omega
    exact_mod_cast h
  by_cases h' : a < t
  · rw [ite_eq_left h'] at ht hk ⊢
    linarith only [ht,hk,hall,h₂,hη,hz,hb']
  · rw [ite_eq_right h'] at ht hk ⊢
    linarith only [ht,hk,hall,h₂,hη,hb']

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {P : Schedules d hx} {i : Fin P.m} {t : ℝ} {T : Labels n}

namespace Realized
variable (Q : Realized P T)

def charge (t : ℝ) (i : Fin P.m) :=
  1 + 2*(P.trial i).z + P.excess i/2 +
  (if c (Q.plan.alt i) < t ∧ t ≤ min (c (Q.plan.a i)) (c (Q.plan.b i)) then 1 else 0) -
  (if c (Q.plan.a i) < t then (P.trial i).z else 0)

theorem local_bill (hT : Greedy P.priorityKey T) (t : ℝ) (i : Fin P.m) :
    (∑ e ∈ P.billing t i, x e) ≤ (P.bought T t i).card + P.excess i / 2 + Q.charge t i := by
  have hu : P.U i ∈ (P.step i).ends := mem_insert_self _ _
  have hv : P.V i ∈ (P.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have hall : P.sent t i (P.U i) + P.sent t i (P.V i) ≤
      P.cap i (P.U i) + P.cap i (P.V i) + 2*(P.trial i).b := by
    linarith only [P.sent_bound t hu,P.sent_bound t hv]
  refine (low_arithmetic (P.cap_min hu) (P.cap_min hv) (P.nonnegative i).2.2.1
    (P.nonnegative i).2.2.2 (show (P.trial i).z = 1-(P.trial i).x-(P.trial i).b from rfl)
    (Q.total_low i t) hall (Q.no_secondary hT) (Q.one_secondary hT) (Q.counted hT t i)).trans_eq ?_
  unfold charge cap excess
  ring

theorem high_count (hT : Greedy P.priorityKey T) (ht : 0 < t) :
    ((T.filter fun e => t ≤ c e).card : ℝ) ≤ (∑ e ∈ levelSet c t, x e) +
      ∑ i ∈ P.active t, Q.charge t i :=
  P.threshold hT ht _ (fun i _ => Q.local_bill hT t i)

end Realized
end Reservations.Bands.Schedules
