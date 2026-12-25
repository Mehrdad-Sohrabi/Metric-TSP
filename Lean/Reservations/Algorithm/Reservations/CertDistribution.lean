import Reservations.CertCapped

/-!
# Agreement with the shifted binomial in the matrix test

The finite trial mesh uses the same law as the graph-free target,
including any mass pooled at five. The identity holds also for zero
trials, whose law is concentrated at the shift.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

def finitePoint (m : ℕ) (y : ℝ) (i : ℕ) := (m.choose i:ℝ) * y^i * (1-y)^(m-i)

theorem finite_total (m : ℕ) (y : ℝ) :
    (∑ i ∈ range (m+1), finitePoint m y i) = 1 := by
  calc
    _ = (y+(1-y))^m := by
      rw [add_pow]
      exact sum_congr rfl fun i _ => by unfold finitePoint; ring
    _ = 1 := by rw [add_sub_cancel,one_pow]

theorem finite_cap_advance (k m : ℕ) (y : ℝ) (F : Fin 6 → ℝ) :
    (∑ i ∈ range (m+1), (F (BinomialLaw.cap (k+i))-F 5)*finitePoint m y i) =
    ∑ i ∈ range (5-k), (F (BinomialLaw.cap (k+i))-F 5)*finitePoint m y i := by
  rcases le_total (m+1) (5-k) with h|h
  · refine sum_subset (range_mono h) (fun i _ hi => ?_)
    have hi' := mem_range.not.mp hi
    simp [finitePoint,Nat.choose_eq_zero_of_lt (by omega : m < i)]
  · refine (sum_subset (range_mono h) (fun i _ hi => ?_)).symm
    have hi' := mem_range.not.mp hi
    have he : BinomialLaw.cap (k+i) = 5 := by
      apply Fin.ext
      change min (k+i) 5 = 5
      omega
    rw [he,sub_self,zero_mul]

theorem finite_capped (k m : ℕ) (y : ℝ) :
    capped k (finitePoint m y) = BinomialLaw.binLaw k m y := by
  funext u
  let F := fun j : Fin 6 => if j = u then (1:ℝ) else 0
  have hsum : capped k (finitePoint m y) u = ∑ j, capped k (finitePoint m y) j * F j := by
    simp [F,mul_ite]
  rw [hsum,capped_sum,← finite_cap_advance]
  change _ = ∑ i ∈ range (m+1), F (BinomialLaw.cap (k+i))*finitePoint m y i
  simp only [sub_mul,sum_sub_distrib, ← mul_sum,finite_total,mul_one]
  ring

theorem nodeLaw_eq {m : ℕ} (hm : 0 < m) (k s : ℕ) :
    nodeLaw k m s = BinomialLaw.binLaw k m ((s:ℝ)/(100*m)) := by
  cases m with
  | zero => omega
  | succ m => exact finite_capped k (m+1) _

theorem no_trials (k : ℕ) (y : ℝ) : nodeLaw k 1 0 = BinomialLaw.binLaw k 0 y := by
  rw [nodeLaw_eq (by decide)]
  funext u
  simp [BinomialLaw.binLaw,BinomialLaw.binExp,sum_range_succ]

end Reservations.Exterior.CertKernel
