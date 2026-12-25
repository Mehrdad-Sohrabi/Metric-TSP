import Reservations.CertMesh
import Mathlib.Analysis.Complex.Exponential

/-!
# Positivity and normalization of the explicit mass

At each valid node, any finite initial segment of the mass has total
at most one. The unlisted mass can therefore be pooled at count five.
-/
namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 800000

theorem bin_initial {n s : ℕ} (hn : 0 < n) (hs : s ≤ 100*n) :
    (∀ i, 0 ≤ binPoint n s i) ∧ (∀ k, (∑ i ∈ range k, binPoint n s i) ≤ 1) := by
  let x := (s:ℝ)/(100*n)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : 0 ≤ 1-x := sub_nonneg.mpr
    ((div_le_one (show (0:ℝ) < 100*n by positivity)).mpr (by exact_mod_cast hs))
  have nn (i : ℕ) : 0 ≤ binPoint n s i := by
    change 0 ≤ (n.choose i:ℝ)*x^i*(1-x)^(n-i)
    positivity
  have he : (∑ i ∈ range (n+1), binPoint n s i) = 1 := by
    calc
      (∑ i ∈ range (n+1), binPoint n s i) = (x+(1-x))^n := by
        rw [add_pow]
        refine sum_congr rfl fun i _ => ?_
        change (n.choose i:ℝ)*x^i*(1-x)^(n-i) = _
        ring
      _ = 1 := by rw [add_sub_cancel,one_pow]
  refine ⟨nn,fun k => ?_⟩
  rw [← he]
  rcases le_total k (n+1) with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => nn i)
  · refine le_of_eq (sum_subset (range_mono h) ?_).symm
    intro i _ hi
    have hlo : n < i := by have := mem_range.not.mp hi; omega
    simp [binPoint,Nat.choose_eq_zero_of_lt hlo]

theorem poi_initial (s : ℕ) :
    (∀ i, 0 ≤ poiPoint s i) ∧ (∀ k, (∑ i ∈ range k, poiPoint s i) ≤ 1) := by
  refine ⟨fun i => by unfold poiPoint; positivity,fun k => ?_⟩
  unfold poiPoint
  rw [← mul_sum,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  exact Real.sum_le_exp_of_nonneg (by positivity) _

theorem mesh_initial {E : Endpoint} {n s : ℕ} (pass : lawOK E n s = true) :
    (∀ i, 0 ≤ meshPoint n s i) ∧ (∀ k, (∑ i ∈ range k, meshPoint n s i) ≤ 1) := by
  cases n with
  | zero => exact poi_initial s
  | succ n =>
    have h := (Bool.and_eq_true_iff.mp pass).1
    have hn : s ≤ 100*(n+1) := by
      change (false || Nat.ble s (Nat.mul 100 (n+1))) = true at h
      rw [Bool.false_or, Nat.ble_eq] at h
      exact h
    exact bin_initial (Nat.succ_pos _) hn

end Reservations.Exterior.CertKernel
