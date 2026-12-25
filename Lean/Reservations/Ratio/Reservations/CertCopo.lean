import Reservations.CertKernel
import Reservations.CopoSquare
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# Soundness of the kernel copositivity test (step 1 of the certificate's soundness chain)

`copo_sound`: if `CertKernel.copo x = true` then the real symmetric matrix of `x`
(`valM x i j = P_ij − N_ij`, upper-triangular storage read symmetrically) is copositive in the
sense of `CopoSquare.Copos`.

* `getU`, `getN`: the symmetric 8×8 reading of the 36 stored entries; `valM`, `blockR`.
* `updE_ge`, `updE_mul`: the Schur update only decreases entries, and by at least
  `⌈mⱼ mₖ / pv⌉ ≥ mⱼ mₖ / pv` when both pivot-row entries are negative.
* `pivot_sound`: one pivot at index `t` (`CopoSquare.copos_step` on the block `t..7`).
* `piv0_spec` … `piv7_spec`: the unrolled pivots satisfy the hypotheses of `pivot_sound`.
* `k_sound`, `copo_sound`: the chain of the eight pivots.
-/

namespace Reservations.Exterior.CertKernel
open Finset CopoSquare

/-- The stored entry `(i, j)`, `i ≤ j` (and `0` outside the triangle). -/
def getU (x : M) : ℕ → ℕ → ℕ
  | 0, 0 => x.a0
  | 0, 1 => x.a1
  | 0, 2 => x.a2
  | 0, 3 => x.a3
  | 0, 4 => x.a4
  | 0, 5 => x.a5
  | 0, 6 => x.a6
  | 0, 7 => x.a7
  | 1, 1 => x.a8
  | 1, 2 => x.a9
  | 1, 3 => x.a10
  | 1, 4 => x.a11
  | 1, 5 => x.a12
  | 1, 6 => x.a13
  | 1, 7 => x.a14
  | 2, 2 => x.a15
  | 2, 3 => x.a16
  | 2, 4 => x.a17
  | 2, 5 => x.a18
  | 2, 6 => x.a19
  | 2, 7 => x.a20
  | 3, 3 => x.a21
  | 3, 4 => x.a22
  | 3, 5 => x.a23
  | 3, 6 => x.a24
  | 3, 7 => x.a25
  | 4, 4 => x.a26
  | 4, 5 => x.a27
  | 4, 6 => x.a28
  | 4, 7 => x.a29
  | 5, 5 => x.a30
  | 5, 6 => x.a31
  | 5, 7 => x.a32
  | 6, 6 => x.a33
  | 6, 7 => x.a34
  | 7, 7 => x.a35
  | _, _ => 0

/-- The symmetric reading. -/
def getN (x : M) (i j : ℕ) : ℕ := getU x (min i j) (max i j)

theorem getN_symm (x : M) (i j : ℕ) : getN x i j = getN x j i := by
  unfold getN; rw [min_comm, max_comm]

/-- The real value `P − N` of entry `(i, j)`. -/
def valM (x : SM) (i j : ℕ) : ℝ := (getN x.P i j : ℝ) - (getN x.N i j : ℝ)

/-- The block of indices `t, …, t + n − 1`. -/
def blockR (x : SM) (t n : ℕ) : Fin n → Fin n → ℝ := fun j k => valM x (t + j) (t + k)

/-- Negativity flag and magnitude of entry `(t, j)`. -/
def flag (x : SM) (t j : ℕ) : Bool := Nat.blt (getN x.P t j) (getN x.N t j)
def mag (x : SM) (t j : ℕ) : ℕ := getN x.N t j - getN x.P t j

theorem updE_ge (N : ℕ) (fj fk : Bool) (mj mk pv : ℕ) : N ≤ updE N fj fk mj mk pv := by
  unfold updE; cases fj <;> cases fk <;> simp

theorem updE_comm (N : ℕ) (fj fk : Bool) (mj mk pv : ℕ) :
    updE N fj fk mj mk pv = updE N fk fj mk mj pv := by
  unfold updE; cases fj <;> cases fk <;> simp [Nat.mul_comm]

theorem ceil_mul_ge (a b : ℕ) (hb : 0 < b) : a ≤ b * ((a + (b - 1)) / b) := by
  have h1 := Nat.div_add_mod (a + (b - 1)) b
  have h2 := Nat.mod_lt (a + (b - 1)) hb
  generalize b * ((a + (b - 1)) / b) = Q at h1 ⊢
  omega

theorem updE_mul (N : ℕ) (fj fk : Bool) (mj mk pv : ℕ) (h : pv = 0 → (fj && fk) = false) :
    pv * N + (if fj then mj else 0) * (if fk then mk else 0) ≤ pv * updE N fj fk mj mk pv := by
  unfold updE
  cases fj <;> cases fk <;> simp
  rcases Nat.eq_zero_or_pos pv with h0 | h0
  · simp [h0] at h
  · have := ceil_mul_ge (mj * mk) pv h0
    have e : (mj * mk + (pv - 1)).div pv = (mj * mk + (pv - 1)) / pv := rfl
    rw [e, Nat.mul_add]
    linarith

theorem flag_true {x : SM} {t j : ℕ} (h : flag x t j = true) :
    getN x.P t j < getN x.N t j := by
  unfold flag at h; simpa [Nat.blt_eq] using h

theorem flag_false {x : SM} {t j : ℕ} (h : flag x t j = false) :
    getN x.N t j ≤ getN x.P t j := by
  unfold flag at h
  have h' : ¬ (getN x.P t j < getN x.N t j) := by rw [← Nat.blt_eq]; simp [h]
  omega

/-- **One pivot.** -/
theorem pivot_sound (x y : SM) (t n : ℕ) (hpiv : getN x.N t t ≤ getN x.P t t)
    (hzero : getN x.P t t - getN x.N t t = 0 → ∀ j, t < j → j ≤ t + n → flag x t j = false)
    (hP : ∀ j k, t < j → j ≤ t + n → t < k → k ≤ t + n → getN y.P j k = getN x.P j k)
    (hN0 : ∀ j k, t < j → j ≤ t + n → t < k → k ≤ t + n → j ≤ k →
      getN y.N j k = updE (getN x.N j k) (flag x t j) (flag x t k) (mag x t j) (mag x t k)
        (getN x.P t t - getN x.N t t))
    (hy : Copos (blockR y (t+1) n)) : Copos (blockR x t (n+1)) := by
  have hN : ∀ j k, t < j → j ≤ t + n → t < k → k ≤ t + n →
      getN y.N j k = updE (getN x.N j k) (flag x t j) (flag x t k) (mag x t j) (mag x t k)
        (getN x.P t t - getN x.N t t) := by
    intro j k h1 h2 h3 h4
    rcases le_total j k with hjk | hjk
    · exact hN0 j k h1 h2 h3 h4 hjk
    · rw [getN_symm, hN0 k j h3 h4 h1 h2 hjk, getN_symm x.N k j, updE_comm]
  set pv := getN x.P t t - getN x.N t t with hpv
  set nv : Fin n → ℝ := fun j => if flag x t (t + 1 + j) then (mag x t (t + 1 + j) : ℝ) else 0
    with hnv
  have hX00 : blockR x t (n+1) 0 0 = (pv : ℝ) := by
    simp only [blockR, valM, Fin.val_zero, add_zero, hpv]
    rw [Nat.cast_sub hpiv]
  have hidx : ∀ j : Fin n, t + ((j.succ : Fin (n+1)) : ℕ) = t + 1 + j := fun j => by
    simp [Fin.val_succ]; omega
  refine copos_step (blockR x t (n+1)) nv (blockR y (t+1) n) ?_ ?_ ?_ ?_ ?_ ?_ hy
  · rw [hX00]; exact Nat.cast_nonneg _
  · intro j; simp only [hnv]; split_ifs <;> simp
  · intro j
    simp only [blockR, valM, Fin.val_zero, add_zero, hidx, hnv]
    split_ifs with hf
    · have := flag_true hf
      simp only [mag]; rw [Nat.cast_sub this.le]; linarith
    · have := flag_false (Bool.eq_false_iff.mpr hf)
      have : (getN x.N t (t + 1 + j) : ℝ) ≤ getN x.P t (t + 1 + j) := by exact_mod_cast this
      linarith
  · intro j
    simp only [blockR, valM, Fin.val_zero, add_zero, hidx, hnv]
    rw [getN_symm x.P (t + 1 + j) t, getN_symm x.N (t + 1 + j) t]
    split_ifs with hf
    · have := flag_true hf
      simp only [mag]; rw [Nat.cast_sub this.le]; linarith
    · have := flag_false (Bool.eq_false_iff.mpr hf)
      have : (getN x.N t (t + 1 + j) : ℝ) ≤ getN x.P t (t + 1 + j) := by exact_mod_cast this
      linarith
  · intro j k
    have hj := j.isLt; have hk := k.isLt
    simp only [blockR, valM, hidx]
    rw [hP _ _ (by omega) (by omega) (by omega) (by omega),
      hN _ _ (by omega) (by omega) (by omega) (by omega)]
    have := updE_ge (getN x.N (t + 1 + j) (t + 1 + k)) (flag x t (t + 1 + j))
      (flag x t (t + 1 + k)) (mag x t (t + 1 + j)) (mag x t (t + 1 + k)) pv
    have : (getN x.N (t + 1 + j) (t + 1 + k) : ℝ) ≤ (updE (getN x.N (t + 1 + j) (t + 1 + k))
      (flag x t (t + 1 + j)) (flag x t (t + 1 + k)) (mag x t (t + 1 + j)) (mag x t (t + 1 + k))
      pv : ℝ) := by exact_mod_cast this
    linarith
  · intro j k
    have hj := j.isLt; have hk := k.isLt
    rw [hX00]
    simp only [blockR, valM, hidx, hnv]
    rw [hP _ _ (by omega) (by omega) (by omega) (by omega),
      hN _ _ (by omega) (by omega) (by omega) (by omega)]
    have hu := updE_mul (getN x.N (t + 1 + j) (t + 1 + k)) (flag x t (t + 1 + j))
      (flag x t (t + 1 + k)) (mag x t (t + 1 + j)) (mag x t (t + 1 + k)) pv (by
        intro h0
        rw [hzero h0 (t + 1 + j) (by omega) (by omega)]
        simp)
    have hu' : (pv : ℝ) * (getN x.N (t + 1 + j) (t + 1 + k) : ℝ) +
        (if flag x t (t + 1 + j) then (mag x t (t + 1 + j) : ℝ) else 0) *
          (if flag x t (t + 1 + k) then (mag x t (t + 1 + k) : ℝ) else 0) ≤
        (pv : ℝ) * (updE (getN x.N (t + 1 + j) (t + 1 + k)) (flag x t (t + 1 + j))
          (flag x t (t + 1 + k)) (mag x t (t + 1 + j)) (mag x t (t + 1 + k)) pv : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hu
      push_cast at this
      split_ifs at this ⊢ <;> simpa using this
    nlinarith

theorem piv0_spec (x y : SM) (h : piv0 x = some y) :
    getN x.N 0 0 ≤ getN x.P 0 0 ∧
    (getN x.P 0 0 - getN x.N 0 0 = 0 → ∀ j, 0 < j → j ≤ 0 + 7 → flag x 0 j = false) ∧
    (∀ j k, 0 < j → j ≤ 0 + 7 → 0 < k → k ≤ 0 + 7 → getN y.P j k = getN x.P j k) ∧
    (∀ j k, 0 < j → j ≤ 0 + 7 → 0 < k → k ≤ 0 + 7 → j ≤ k →
      getN y.N j k = updE (getN x.N j k) (flag x 0 j) (flag x 0 k) (mag x 0 j) (mag x 0 k)
        (getN x.P 0 0 - getN x.N 0 0)) := by
  unfold piv0 at h
  split at h
  · cases h
  · rename_i hb
    dsimp only at h
    split at h
    · cases h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : ¬ (x.P.a0 < x.N.a0) := by rw [← Nat.blt_eq]; simp [hb]
        show x.N.a0 ≤ x.P.a0
        omega
      · intro h0 j hj1 hj2
        have h0' : Nat.beq (Nat.sub x.P.a0 x.N.a0) 0 = true := by
          simpa [getN, getU] using h0
        rw [h0', Bool.true_and] at hz
        simp only [Bool.or_eq_false_iff] at hz
        interval_cases j
        · exact hz.1.1.1.1.1.1
        · exact hz.1.1.1.1.1.2
        · exact hz.1.1.1.1.2
        · exact hz.1.1.1.2
        · exact hz.1.1.2
        · exact hz.1.2
        · exact hz.2
      · intro j k _ _ _ _; rfl
      · intro j k hj1 hj2 hk1 hk2 hjk
        interval_cases j <;> interval_cases k <;> rfl

theorem piv1_spec (x y : SM) (h : piv1 x = some y) :
    getN x.N 1 1 ≤ getN x.P 1 1 ∧
    (getN x.P 1 1 - getN x.N 1 1 = 0 → ∀ j, 1 < j → j ≤ 1 + 6 → flag x 1 j = false) ∧
    (∀ j k, 1 < j → j ≤ 1 + 6 → 1 < k → k ≤ 1 + 6 → getN y.P j k = getN x.P j k) ∧
    (∀ j k, 1 < j → j ≤ 1 + 6 → 1 < k → k ≤ 1 + 6 → j ≤ k →
      getN y.N j k = updE (getN x.N j k) (flag x 1 j) (flag x 1 k) (mag x 1 j) (mag x 1 k)
        (getN x.P 1 1 - getN x.N 1 1)) := by
  unfold piv1 at h
  split at h
  · cases h
  · rename_i hb
    dsimp only at h
    split at h
    · cases h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : ¬ (x.P.a8 < x.N.a8) := by rw [← Nat.blt_eq]; simp [hb]
        show x.N.a8 ≤ x.P.a8
        omega
      · intro h0 j hj1 hj2
        have h0' : Nat.beq (Nat.sub x.P.a8 x.N.a8) 0 = true := by
          simpa [getN, getU] using h0
        rw [h0', Bool.true_and] at hz
        simp only [Bool.or_eq_false_iff] at hz
        interval_cases j
        · exact hz.1.1.1.1.1
        · exact hz.1.1.1.1.2
        · exact hz.1.1.1.2
        · exact hz.1.1.2
        · exact hz.1.2
        · exact hz.2
      · intro j k _ _ _ _; rfl
      · intro j k hj1 hj2 hk1 hk2 hjk
        interval_cases j <;> interval_cases k <;> rfl

theorem piv2_spec (x y : SM) (h : piv2 x = some y) :
    getN x.N 2 2 ≤ getN x.P 2 2 ∧
    (getN x.P 2 2 - getN x.N 2 2 = 0 → ∀ j, 2 < j → j ≤ 2 + 5 → flag x 2 j = false) ∧
    (∀ j k, 2 < j → j ≤ 2 + 5 → 2 < k → k ≤ 2 + 5 → getN y.P j k = getN x.P j k) ∧
    (∀ j k, 2 < j → j ≤ 2 + 5 → 2 < k → k ≤ 2 + 5 → j ≤ k →
      getN y.N j k = updE (getN x.N j k) (flag x 2 j) (flag x 2 k) (mag x 2 j) (mag x 2 k)
        (getN x.P 2 2 - getN x.N 2 2)) := by
  unfold piv2 at h
  split at h
  · cases h
  · rename_i hb
    dsimp only at h
    split at h
    · cases h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : ¬ (x.P.a15 < x.N.a15) := by rw [← Nat.blt_eq]; simp [hb]
        show x.N.a15 ≤ x.P.a15
        omega
      · intro h0 j hj1 hj2
        have h0' : Nat.beq (Nat.sub x.P.a15 x.N.a15) 0 = true := by
          simpa [getN, getU] using h0
        rw [h0', Bool.true_and] at hz
        simp only [Bool.or_eq_false_iff] at hz
        interval_cases j
        · exact hz.1.1.1.1
        · exact hz.1.1.1.2
        · exact hz.1.1.2
        · exact hz.1.2
        · exact hz.2
      · intro j k _ _ _ _; rfl
      · intro j k hj1 hj2 hk1 hk2 hjk
        interval_cases j <;> interval_cases k <;> rfl

theorem piv3_spec (x y : SM) (h : piv3 x = some y) :
    getN x.N 3 3 ≤ getN x.P 3 3 ∧
    (getN x.P 3 3 - getN x.N 3 3 = 0 → ∀ j, 3 < j → j ≤ 3 + 4 → flag x 3 j = false) ∧
    (∀ j k, 3 < j → j ≤ 3 + 4 → 3 < k → k ≤ 3 + 4 → getN y.P j k = getN x.P j k) ∧
    (∀ j k, 3 < j → j ≤ 3 + 4 → 3 < k → k ≤ 3 + 4 → j ≤ k →
      getN y.N j k = updE (getN x.N j k) (flag x 3 j) (flag x 3 k) (mag x 3 j) (mag x 3 k)
        (getN x.P 3 3 - getN x.N 3 3)) := by
  unfold piv3 at h
  split at h
  · cases h
  · rename_i hb
    dsimp only at h
    split at h
    · cases h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : ¬ (x.P.a21 < x.N.a21) := by rw [← Nat.blt_eq]; simp [hb]
        show x.N.a21 ≤ x.P.a21
        omega
      · intro h0 j hj1 hj2
        have h0' : Nat.beq (Nat.sub x.P.a21 x.N.a21) 0 = true := by
          simpa [getN, getU] using h0
        rw [h0', Bool.true_and] at hz
        simp only [Bool.or_eq_false_iff] at hz
        interval_cases j
        · exact hz.1.1.1
        · exact hz.1.1.2
        · exact hz.1.2
        · exact hz.2
      · intro j k _ _ _ _; rfl
      · intro j k hj1 hj2 hk1 hk2 hjk
        interval_cases j <;> interval_cases k <;> rfl

theorem piv4_spec (x y : SM) (h : piv4 x = some y) :
    getN x.N 4 4 ≤ getN x.P 4 4 ∧
    (getN x.P 4 4 - getN x.N 4 4 = 0 → ∀ j, 4 < j → j ≤ 4 + 3 → flag x 4 j = false) ∧
    (∀ j k, 4 < j → j ≤ 4 + 3 → 4 < k → k ≤ 4 + 3 → getN y.P j k = getN x.P j k) ∧
    (∀ j k, 4 < j → j ≤ 4 + 3 → 4 < k → k ≤ 4 + 3 → j ≤ k →
      getN y.N j k = updE (getN x.N j k) (flag x 4 j) (flag x 4 k) (mag x 4 j) (mag x 4 k)
        (getN x.P 4 4 - getN x.N 4 4)) := by
  unfold piv4 at h
  split at h
  · cases h
  · rename_i hb
    dsimp only at h
    split at h
    · cases h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : ¬ (x.P.a26 < x.N.a26) := by rw [← Nat.blt_eq]; simp [hb]
        show x.N.a26 ≤ x.P.a26
        omega
      · intro h0 j hj1 hj2
        have h0' : Nat.beq (Nat.sub x.P.a26 x.N.a26) 0 = true := by
          simpa [getN, getU] using h0
        rw [h0', Bool.true_and] at hz
        simp only [Bool.or_eq_false_iff] at hz
        interval_cases j
        · exact hz.1.1
        · exact hz.1.2
        · exact hz.2
      · intro j k _ _ _ _; rfl
      · intro j k hj1 hj2 hk1 hk2 hjk
        interval_cases j <;> interval_cases k <;> rfl

theorem piv5_spec (x y : SM) (h : piv5 x = some y) :
    getN x.N 5 5 ≤ getN x.P 5 5 ∧
    (getN x.P 5 5 - getN x.N 5 5 = 0 → ∀ j, 5 < j → j ≤ 5 + 2 → flag x 5 j = false) ∧
    (∀ j k, 5 < j → j ≤ 5 + 2 → 5 < k → k ≤ 5 + 2 → getN y.P j k = getN x.P j k) ∧
    (∀ j k, 5 < j → j ≤ 5 + 2 → 5 < k → k ≤ 5 + 2 → j ≤ k →
      getN y.N j k = updE (getN x.N j k) (flag x 5 j) (flag x 5 k) (mag x 5 j) (mag x 5 k)
        (getN x.P 5 5 - getN x.N 5 5)) := by
  unfold piv5 at h
  split at h
  · cases h
  · rename_i hb
    dsimp only at h
    split at h
    · cases h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : ¬ (x.P.a30 < x.N.a30) := by rw [← Nat.blt_eq]; simp [hb]
        show x.N.a30 ≤ x.P.a30
        omega
      · intro h0 j hj1 hj2
        have h0' : Nat.beq (Nat.sub x.P.a30 x.N.a30) 0 = true := by
          simpa [getN, getU] using h0
        rw [h0', Bool.true_and] at hz
        simp only [Bool.or_eq_false_iff] at hz
        interval_cases j
        · exact hz.1
        · exact hz.2
      · intro j k _ _ _ _; rfl
      · intro j k hj1 hj2 hk1 hk2 hjk
        interval_cases j <;> interval_cases k <;> rfl

theorem piv6_spec (x y : SM) (h : piv6 x = some y) :
    getN x.N 6 6 ≤ getN x.P 6 6 ∧
    (getN x.P 6 6 - getN x.N 6 6 = 0 → ∀ j, 6 < j → j ≤ 6 + 1 → flag x 6 j = false) ∧
    (∀ j k, 6 < j → j ≤ 6 + 1 → 6 < k → k ≤ 6 + 1 → getN y.P j k = getN x.P j k) ∧
    (∀ j k, 6 < j → j ≤ 6 + 1 → 6 < k → k ≤ 6 + 1 → j ≤ k →
      getN y.N j k = updE (getN x.N j k) (flag x 6 j) (flag x 6 k) (mag x 6 j) (mag x 6 k)
        (getN x.P 6 6 - getN x.N 6 6)) := by
  unfold piv6 at h
  split at h
  · cases h
  · rename_i hb
    dsimp only at h
    split at h
    · cases h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : ¬ (x.P.a33 < x.N.a33) := by rw [← Nat.blt_eq]; simp [hb]
        show x.N.a33 ≤ x.P.a33
        omega
      · intro h0 j hj1 hj2
        have h0' : Nat.beq (Nat.sub x.P.a33 x.N.a33) 0 = true := by
          simpa [getN, getU] using h0
        rw [h0', Bool.true_and] at hz
        interval_cases j
        · exact hz
      · intro j k _ _ _ _; rfl
      · intro j k hj1 hj2 hk1 hk2 hjk
        interval_cases j; interval_cases k; rfl

theorem piv7_spec (x y : SM) (h : piv7 x = some y) :
    getN x.N 7 7 ≤ getN x.P 7 7 ∧
    (getN x.P 7 7 - getN x.N 7 7 = 0 → ∀ j, 7 < j → j ≤ 7 + 0 → flag x 7 j = false) ∧
    (∀ j k, 7 < j → j ≤ 7 + 0 → 7 < k → k ≤ 7 + 0 → getN y.P j k = getN x.P j k) ∧
    (∀ j k, 7 < j → j ≤ 7 + 0 → 7 < k → k ≤ 7 + 0 → j ≤ k →
      getN y.N j k = updE (getN x.N j k) (flag x 7 j) (flag x 7 k) (mag x 7 j) (mag x 7 k)
        (getN x.P 7 7 - getN x.N 7 7)) := by
  unfold piv7 at h
  split at h
  · cases h
  · rename_i hb
    dsimp only at h
    split at h
    · cases h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : ¬ (x.P.a35 < x.N.a35) := by rw [← Nat.blt_eq]; simp [hb]
        show x.N.a35 ≤ x.P.a35
        omega
      · intro _ j hj1 hj2
        omega
      · intro j k _ _ _ _; rfl
      · intro j k hj1 hj2 hk1 hk2 hjk
        omega

theorem k8_sound (x : SM) : Copos (blockR x 8 0) := by
  intro z _
  simp [qform]

theorem k7_sound (x : SM) (h : k7 x = true) : Copos (blockR x 7 (0+1)) := by
  unfold k7 at h
  split at h
  · cases h
  · rename_i y hy
    obtain ⟨a, b, c, d⟩ := piv7_spec x y hy
    exact pivot_sound x y 7 0 a b c d (k8_sound y)

theorem k6_sound (x : SM) (h : k6 x = true) : Copos (blockR x 6 (1+1)) := by
  unfold k6 at h
  split at h
  · cases h
  · rename_i y hy
    obtain ⟨a, b, c, d⟩ := piv6_spec x y hy
    exact pivot_sound x y 6 1 a b c d (k7_sound y h)

theorem k5_sound (x : SM) (h : k5 x = true) : Copos (blockR x 5 (2+1)) := by
  unfold k5 at h
  split at h
  · cases h
  · rename_i y hy
    obtain ⟨a, b, c, d⟩ := piv5_spec x y hy
    exact pivot_sound x y 5 2 a b c d (k6_sound y h)

theorem k4_sound (x : SM) (h : k4 x = true) : Copos (blockR x 4 (3+1)) := by
  unfold k4 at h
  split at h
  · cases h
  · rename_i y hy
    obtain ⟨a, b, c, d⟩ := piv4_spec x y hy
    exact pivot_sound x y 4 3 a b c d (k5_sound y h)

theorem k3_sound (x : SM) (h : k3 x = true) : Copos (blockR x 3 (4+1)) := by
  unfold k3 at h
  split at h
  · cases h
  · rename_i y hy
    obtain ⟨a, b, c, d⟩ := piv3_spec x y hy
    exact pivot_sound x y 3 4 a b c d (k4_sound y h)

theorem k2_sound (x : SM) (h : k2 x = true) : Copos (blockR x 2 (5+1)) := by
  unfold k2 at h
  split at h
  · cases h
  · rename_i y hy
    obtain ⟨a, b, c, d⟩ := piv2_spec x y hy
    exact pivot_sound x y 2 5 a b c d (k3_sound y h)

theorem k1_sound (x : SM) (h : k1 x = true) : Copos (blockR x 1 (6+1)) := by
  unfold k1 at h
  split at h
  · cases h
  · rename_i y hy
    obtain ⟨a, b, c, d⟩ := piv1_spec x y hy
    exact pivot_sound x y 1 6 a b c d (k2_sound y h)

theorem k0_sound (x : SM) (h : k0 x = true) : Copos (blockR x 0 (7+1)) := by
  unfold k0 at h
  split at h
  · cases h
  · rename_i y hy
    obtain ⟨a, b, c, d⟩ := piv0_spec x y hy
    exact pivot_sound x y 0 7 a b c d (k1_sound y h)

/-- **Soundness of the kernel copositivity test.** -/
theorem copo_sound (x : SM) (h : copo x = true) : Copos (fun i j : Fin 8 => valM x i j) := by
  have e : blockR x 0 (7+1) = fun i j : Fin 8 => valM x i j := by
    funext i j; simp [blockR]
  rw [← e]
  exact k0_sound x h


end Reservations.Exterior.CertKernel
