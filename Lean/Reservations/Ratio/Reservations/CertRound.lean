import Reservations.CertCopo
import Mathlib.Tactic.FinCases

/-!
# Rounding and entrywise linearity of the kernel controls (step 2 of the soundness chain, part 1)

* `rnd1_le`, `valM_rnd_le`: a rounded control entry `rnd1 pos neg dv e₂` is at most
  `(pos − neg)/dv − e₂` (floor rounding, margin `e₂`).
* `getN_rnd_P`, `getN_rnd_N`: the entries of `rnd pos negS negZ dv e₂` are `rnd1 pos (negS + negZ_ij)`.
* `getN_lin1` … `getN_lin6`, `getN_add2` … `getN_add4`: the matrix combinations act entrywise.

With these, the identity "control = ⌊class sum / class size⌋ − e₂" reduces to one scalar
identity per class (the convolution regrouping of the 2⁸ binary-argument vertex values).
-/

namespace Reservations.Exterior.CertKernel
open Finset

theorem rnd1_le (pos neg dv e2 : ℕ) (hdv : 0 < dv) :
    ((rnd1 pos neg dv e2).1 : ℝ) - (rnd1 pos neg dv e2).2 ≤ ((pos : ℝ) - neg) / dv - e2 := by
  have hdvR : (0 : ℝ) < dv := by exact_mod_cast hdv
  unfold rnd1
  split
  · rename_i h
    have hle : neg ≤ pos := by rw [← Nat.ble_eq]; exact h
    change (((pos - neg) / dv : ℕ) : ℝ) - (e2 : ℝ) ≤ _
    have hfl : (((pos - neg) / dv : ℕ) : ℝ) ≤ ((pos - neg : ℕ) : ℝ) / dv := by
      rw [le_div_iff₀ hdvR]
      have := Nat.div_mul_le_self (pos - neg) dv
      exact_mod_cast this
    have hc : ((pos - neg : ℕ) : ℝ) = (pos : ℝ) - neg := Nat.cast_sub hle
    rw [hc] at hfl
    linarith
  · rename_i h
    have hlt : pos < neg := by
      have : ¬ (neg ≤ pos) := by
        intro hc; rw [← Nat.ble_eq] at hc; rw [hc] at h; cases h
      omega
    change ((0 : ℕ) : ℝ) - (((neg - pos + (dv - 1)) / dv + e2 : ℕ) : ℝ) ≤ _
    have hce : ((neg - pos : ℕ) : ℝ) / dv ≤ (((neg - pos + (dv - 1)) / dv : ℕ) : ℝ) := by
      rw [div_le_iff₀ hdvR]
      have h1 := Nat.div_add_mod (neg - pos + (dv - 1)) dv
      have h2 := Nat.mod_lt (neg - pos + (dv - 1)) hdv
      have : neg - pos ≤ (neg - pos + (dv - 1)) / dv * dv := by
        generalize (neg - pos + (dv - 1)) / dv = q at h1 ⊢
        rw [Nat.mul_comm] at h1
        generalize q * dv = Q at h1 ⊢
        omega
      exact_mod_cast this
    have hc : ((neg - pos : ℕ) : ℝ) = (neg : ℝ) - pos := Nat.cast_sub hlt.le
    rw [hc] at hce
    push_cast
    have e : ((neg : ℝ) - pos) / dv = -(((pos : ℝ) - neg) / dv) := by ring
    rw [e] at hce
    linarith

theorem getN_rnd_P (pos negS : ℕ) (negZ : M) (dv e2 : ℕ) (i j : Fin 8) :
    getN (rnd pos negS negZ dv e2).P i j = (rnd1 pos (negS + getN negZ i j) dv e2).1 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem getN_rnd_N (pos negS : ℕ) (negZ : M) (dv e2 : ℕ) (i j : Fin 8) :
    getN (rnd pos negS negZ dv e2).N i j = (rnd1 pos (negS + getN negZ i j) dv e2).2 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- A rounded control is entrywise at most `(pos − negS − negZ_ij)/dv − e₂`. -/
theorem valM_rnd_le (pos negS : ℕ) (negZ : M) (dv e2 : ℕ) (hdv : 0 < dv) (i j : Fin 8) :
    valM (rnd pos negS negZ dv e2) i j ≤
      ((pos : ℝ) - (negS + getN negZ i j)) / dv - e2 := by
  unfold valM
  rw [getN_rnd_P, getN_rnd_N]
  have := rnd1_le pos (negS + getN negZ i j) dv e2 hdv
  push_cast at this
  exact this

theorem getN_lin1 (c0 : ℕ) (x0 : M) (i j : Fin 8) :
    getN (lin1 c0 x0) i j = c0 * getN x0 i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem getN_lin2 (c0 : ℕ) (x0 : M) (c1 : ℕ) (x1 : M) (i j : Fin 8) :
    getN (lin2 c0 x0 c1 x1) i j = c0 * getN x0 i j + c1 * getN x1 i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem getN_lin3 (c0 : ℕ) (x0 : M) (c1 : ℕ) (x1 : M) (c2 : ℕ) (x2 : M) (i j : Fin 8) :
    getN (lin3 c0 x0 c1 x1 c2 x2) i j = c0 * getN x0 i j + c1 * getN x1 i j + c2 * getN x2 i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem getN_lin4 (c0 : ℕ) (x0 : M) (c1 : ℕ) (x1 : M) (c2 : ℕ) (x2 : M) (c3 : ℕ) (x3 : M) (i j : Fin 8) :
    getN (lin4 c0 x0 c1 x1 c2 x2 c3 x3) i j = c0 * getN x0 i j + c1 * getN x1 i j + c2 * getN x2 i j + c3 * getN x3 i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem getN_lin5 (c0 : ℕ) (x0 : M) (c1 : ℕ) (x1 : M) (c2 : ℕ) (x2 : M) (c3 : ℕ) (x3 : M) (c4 : ℕ) (x4 : M) (i j : Fin 8) :
    getN (lin5 c0 x0 c1 x1 c2 x2 c3 x3 c4 x4) i j = c0 * getN x0 i j + c1 * getN x1 i j + c2 * getN x2 i j + c3 * getN x3 i j + c4 * getN x4 i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem getN_lin6 (c0 : ℕ) (x0 : M) (c1 : ℕ) (x1 : M) (c2 : ℕ) (x2 : M) (c3 : ℕ) (x3 : M) (c4 : ℕ) (x4 : M) (c5 : ℕ) (x5 : M) (i j : Fin 8) :
    getN (lin6 c0 x0 c1 x1 c2 x2 c3 x3 c4 x4 c5 x5) i j = c0 * getN x0 i j + c1 * getN x1 i j + c2 * getN x2 i j + c3 * getN x3 i j + c4 * getN x4 i j + c5 * getN x5 i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem getN_add2 (x0 : M) (x1 : M) (i j : Fin 8) :
    getN (add2 x0 x1) i j = getN x0 i j + getN x1 i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem getN_add3 (x0 : M) (x1 : M) (x2 : M) (i j : Fin 8) :
    getN (add3 x0 x1 x2) i j = getN x0 i j + getN x1 i j + getN x2 i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem getN_add4 (x0 : M) (x1 : M) (x2 : M) (x3 : M) (i j : Fin 8) :
    getN (add4 x0 x1 x2 x3) i j = getN x0 i j + getN x1 i j + getN x2 i j + getN x3 i j := by
  fin_cases i <;> fin_cases j <;> rfl

end Reservations.Exterior.CertKernel
