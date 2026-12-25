import Reservations.CertBinomial
import Reservations.CertInteger

/-!
# Upper bounds for the shifted charge matrices

The two accumulators collect positive and negative differences from
the tail, each using the appropriate side of the probability enclosure.
The last rounding operation remains a valid upper bound even when its
input would be negative. No monotonicity of the charge table is needed.
-/

namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

theorem mclamp_bound (P N : ℕ) : ((P:ℝ)-N)/100000000 ≤ (mclamp P N : ℝ) := by
  by_cases h : N ≤ P
  · have hr := (nat_round (show 0 < 100000000 by decide) (P-N)).2
    rw [Nat.cast_sub h, Nat.cast_ofNat] at hr
    unfold mclamp
    rw [Nat.ble_eq.mpr h]
    exact hr
  · have ht : (P:ℝ) ≤ N := by exact_mod_cast le_of_not_ge h
    exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by norm_num)).trans
      (Nat.cast_nonneg _)

def acc (t : ℕ) (p : P5) (x : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (100000000*t, 0)
  | i+1 => let a := acc t p x i
           (a.1+(x i-t)*p.hi i, a.2+(t-x i)*p.lo i)

theorem acc_step {t i : ℕ} {p : P5} {f : ℕ → ℝ}
    (hp : p.Bounds f) (hi : i ≤ 4) (x : ℕ) :
    100000000*((x:ℝ)-t)*f i ≤
      (((x-t)*p.hi i:ℕ):ℝ) - (((t-x)*p.lo i:ℕ):ℝ) := by
  rcases le_total t x with h | h
  · have hx : (t:ℝ) ≤ x := by exact_mod_cast h
    have hx' := mul_le_mul_of_nonneg_left (hp i hi).2 (sub_nonneg.mpr hx)
    rw [Nat.sub_eq_zero_of_le h, zero_mul, Nat.cast_zero, sub_zero, Nat.cast_mul, Nat.cast_sub h]
    linarith only [hx']
  · have hx : (x:ℝ) ≤ t := by exact_mod_cast h
    have hx' := mul_le_mul_of_nonneg_left (hp i hi).1 (sub_nonneg.mpr hx)
    rw [Nat.sub_eq_zero_of_le h, zero_mul, Nat.cast_zero, Nat.cast_mul, Nat.cast_sub h]
    linarith only [hx']

theorem acc_bound (t : ℕ) {p : P5} {f : ℕ → ℝ}
    (hp : p.Bounds f) (x : ℕ → ℕ) {n : ℕ} (hn : n ≤ 5) :
    100000000*((t:ℝ) + ∑ i ∈ range n, ((x i:ℝ)-t)*f i) ≤
      ((acc t p x n).1 : ℝ) - (acc t p x n).2 := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    rw [sum_range_succ, acc]
    simp only [Nat.cast_add]
    linarith only [ih (by omega), acc_step (t:=t) hp (by omega : n ≤ 4) (x n)]

def T5.atIndex (x : T5) : ℕ → M
  | 0 => x.j0
  | 1 => x.j1
  | 2 => x.j2
  | 3 => x.j3
  | _ => x.j4

def T5.shifted (x : T5) (a b : Fin 8) (k i : ℕ) := getN (x.atIndex (k+i)) a b

def T5.mean (x : T5) (t : ℕ) (p : P5) : ℕ → M
  | 0 => meanK0 t x p
  | 1 => meanK1 t x p
  | 2 => meanK2 t x p
  | _ => meanK3 t x p

theorem mean_eq (t : ℕ) (p : P5) (x : T5) (a b : Fin 8) {k : ℕ} (hk : k ≤ 3) :
    getN (x.mean t p k) a b =
      mclamp (acc t p (x.shifted a b k) (5-k)).1 (acc t p (x.shifted a b k) (5-k)).2 := by
  interval_cases k <;> fin_cases a <;> fin_cases b <;> rfl

theorem mean_bound (t : ℕ) {p : P5} {f : ℕ → ℝ} (hp : p.Bounds f) (x : T5)
    (a b : Fin 8) {k : ℕ} (hk : k ≤ 3) :
    (t:ℝ) + (∑ i ∈ range (5-k), ((x.shifted a b k i:ℝ)-t)*f i) ≤
      (getN (x.mean t p k) a b : ℝ) := by
  rw [mean_eq t p x a b hk]
  refine le_trans ?_ (mclamp_bound _ _)
  linarith only [acc_bound t hp (x.shifted a b k) (Nat.sub_le 5 k)]

end Reservations.Exterior.CertKernel
