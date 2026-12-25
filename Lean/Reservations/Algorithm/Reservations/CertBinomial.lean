import Reservations.CertKernel
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outward bounds for the finite binomial laws

The first five probabilities are enclosed by rounding down and up in
units of 10⁻⁸. The shift k is applied afterwards. This file treats all
positive integer trial counts, including the cases of zero success
probability, probability one and a coefficient above the support.
-/
namespace Reservations.Exterior.CertKernel
set_option maxHeartbeats 1200000

def P5.hi (p : P5) : ℕ → ℕ
  | 0 => p.h0
  | 1 => p.h1
  | 2 => p.h2
  | 3 => p.h3
  | _ => p.h4

def P5.lo (p : P5) : ℕ → ℕ
  | 0 => p.l0
  | 1 => p.l1
  | 2 => p.l2
  | 3 => p.l3
  | _ => p.l4

def P5.Bounds (p : P5) (f : ℕ → ℝ) : Prop :=
  ∀ j, j ≤ 4 → (p.lo j : ℝ) ≤ 100000000 * f j ∧ 100000000 * f j ≤ (p.hi j : ℝ)

theorem nat_round {D : ℕ} (hD : 0 < D) (u : ℕ) :
    ((u/D : ℕ):ℝ) ≤ (u:ℝ) / D ∧ (u:ℝ) / D ≤ (((u+(D-1))/D : ℕ):ℝ) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · exact_mod_cast Nat.div_mul_le_self u D
  · have hp := Nat.div_add_mod (u+(D-1)) D
    have hm := Nat.mod_lt (u+(D-1)) hD
    rw [Nat.mul_comm] at hp
    exact_mod_cast (by omega : u ≤ (u+(D-1))/D*D)

theorem ceil_le_cap {D u a : ℕ} (hD : 0 < D) (h : u ≤ a*D) : (u+(D-1))/D ≤ a := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hD, Nat.succ_mul]
  omega

theorem ch4_eq (n : ℕ) {j : ℕ} (h : j ≤ 4) : ch4 n j = n.choose j := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  interval_cases j <;>
    norm_num [ch4, Nat.descFactorial, Nat.factorial] <;> congr 1 <;> ring

/-- The binomial mass at j with parameter s/(100 n). -/
noncomputable def binPoint (n s j : ℕ) : ℝ :=
  let x := (s:ℝ)/(100*n)
  n.choose j * x^j * (1-x)^(n-j)

theorem binNum_exact {n s j : ℕ} (hn : 0 < n) (hs : s ≤ 100*n) (hj : j ≤ 4) :
    (binNum n s j:ℝ) / (((100*n)^n : ℕ):ℝ) = 100000000 * binPoint n s j := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn0 : (100:ℝ) * n ≠ 0 := by positivity
  change ((100000000 * ch4 n j * s^j * (100*n-s)^(n-j) : ℕ):ℝ) / _ = _
  rw [ch4_eq n hj]
  unfold binPoint
  simp only [Nat.cast_mul, Nat.cast_sub hs, Nat.cast_pow, Nat.cast_ofNat]
  by_cases h : j ≤ n
  · rw [show 1-(s:ℝ)/(100*n) = (100*n - s)/(100*n) by field_simp]
    rw [div_pow, div_pow]
    have hden : ((100:ℝ)*n)^n = (100*n)^j * (100*n)^(n-j) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [hden]
    field_simp
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem probsB_bounds {n s : ℕ} (hn : 0 < n) (hs : s ≤ 100*n) :
    (probsB n s).Bounds (binPoint n s) := by
  intro j hj
  rw [← binNum_exact hn hs hj]
  have hr := nat_round (show 0 < (100*n)^n by positivity) (binNum n s j)
  interval_cases j <;> exact hr

theorem probsB_top {n s : ℕ} (hn : 0 < n) :
    (probsB n s).h0 ≤ 100000000 := by
  have h : binNum n s 0 ≤ 100000000 * (100*n)^n := by
    change 100000000 * 1 * s^0 * (100*n-s)^(n-0) ≤ _
    simpa using Nat.mul_le_mul_left 100000000
      (Nat.pow_le_pow_left (Nat.sub_le (100*n) s) n)
  exact ceil_le_cap (show 0 < (100*n)^n by positivity) h

end Reservations.Exterior.CertKernel
