import Reservations.BinomialLaw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Why eight coordinates suffice, one outcome at a time (Draft lines 1331–1349)

The draft's matrix on trial outcomes, for trials `J` with success set `S` (`N = |S|`):
`R_jk = b·1{j≠k}·d(2 + N − Z_j − Z_k) + (ℓ(1 + N − Z_j) + ℓ(1 + N − Z_k))/2` (`Rtr`).

* `pool_le`: pooling trials into coordinates along `φ : J → K` is an upper bound as soon as the
  trial matrix is dominated entrywise by the coordinate matrix.
* `small_entry`: for `N ≤ 4`, if every trial's success is that of its coordinate in the
  eight-coordinate model (pooled trials inactive) and `φ` is injective off the pooled coordinate
  `7`, then `R_jk ≤ ent(φ j, φ k)` ("letting the last diagonal pay as an off-diagonal pair").
* `big_pairs`: for `N ≥ 5` the pair part is at most `5/36` for every weight vector of sum one
  (`2/15` at five by the successful diagonal deduction, `5/36` at six, `1/8` from seven on);
  `big_lengths`: the length part is at most `ℓ₅(r)`; `big_form`: so `hᵀRh ≤ 5b/36 + ℓ₅(r)`.
* `outcome_le_form`: hence `hᵀ R h ≤ zᵀ (BᵀR B) z` (the `MatrixLaw.form` of the outcome) at every
  outcome consistent with the prefix structure, when `Bz` are the pooled weights.
* `avg_le_qf`: averaging, `E[hᵀ R h] ≤ zᵀ E[BᵀR B] z` (`MatrixLaw.qf`) for any law on outcomes
  whose eight-coordinate outcome has law `pr d q₂ q₃ py` and which is consistent with the prefix
  structure at every point (a fixed order of the prefix coupling).
-/

noncomputable section
namespace Reservations.Exterior.EightCoord
open Finset
open MatrixLaw (Out cnt succ chg len ent form pr qf)
open MatrixCorner (u u_sum)

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Success indicator of a trial. -/
def zeta (S : Finset J) (j : J) : ℕ := if j ∈ S then 1 else 0

/-- The real success indicator. -/
def zr (S : Finset J) (j : J) : ℝ := if j ∈ S then 1 else 0

/-- The draft's matrix on trial outcomes (no pair term on the diagonal). -/
def Rtr (b r R c M a : ℝ) (S : Finset J) (j k : J) : ℝ :=
  b * (if j ≠ k then Single.charge r R c M a (2 + S.card - zeta S j - zeta S k) else 0)
    + (Single.lengthCharge r (1 + S.card - zeta S j) +
        Single.lengthCharge r (1 + S.card - zeta S k)) / 2

theorem charge_nonneg {r R c M a : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (hR : 0 ≤ R ∧ R ≤ 1/3)
    (hc : 0 ≤ c ∧ c ≤ 1/4) (ha : 0 ≤ a) (n : ℕ) : 0 ≤ Single.charge r R c M a n := by
  unfold Single.charge
  split_ifs with h3 h4
  · unfold Single.d3 Single.three
    have : max 0 (min M 1.75 - a) ≤ 1.75 :=
      max_le (by norm_num) (by have := min_le_right M (1.75:ℝ); linarith)
    nlinarith
  · unfold Single.d4 Single.price4 Single.four
    have hf : max 0 (min M 2.60 - 2) ≤ 0.6 := max_le (by norm_num) (by
      have := min_le_right M (2.60:ℝ); linarith)
    have hpos : 0 < 16 * (4 - max 0 (min M 2.60 - 2)) := by linarith
    have : 0 ≤ (4 - max 0 (min M 2.60 - 2) - Single.unspent M a) ^ 2 /
        (16 * (4 - max 0 (min M 2.60 - 2))) := div_nonneg (sq_nonneg _) hpos.le
    nlinarith
  · unfold Single.pairCharge
    split_ifs
    · nlinarith
    · positivity

/-- Pooling along `φ`. -/
theorem pool_le {K : Type*} [Fintype K] [DecidableEq K] (φ : J → K) (h : J → ℝ)
    (hh : ∀ j, 0 ≤ h j) (A : J → J → ℝ) (B : K → K → ℝ) (hAB : ∀ j k, A j k ≤ B (φ j) (φ k)) :
    ∑ j, ∑ k, h j * A j k * h k ≤
      ∑ a, ∑ b, (∑ j ∈ univ.filter (fun j => φ j = a), h j) * B a b *
        (∑ k ∈ univ.filter (fun k => φ k = b), h k) := by
  calc ∑ j, ∑ k, h j * A j k * h k ≤ ∑ j, ∑ k, h j * B (φ j) (φ k) * h k :=
        sum_le_sum fun j _ => sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAB j k) (hh j)) (hh k)
    _ = _ := by
      have e : ∀ a b, (∑ j ∈ univ.filter (fun j => φ j = a), h j) * B a b *
          (∑ k ∈ univ.filter (fun k => φ k = b), h k) =
          ∑ j ∈ univ.filter (fun j => φ j = a), ∑ k ∈ univ.filter (fun k => φ k = b),
            h j * B (φ j) (φ k) * h k := by
        intro a b
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun j hj => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        rw [(mem_filter.mp hj).2, (mem_filter.mp hk).2]
      simp only [e]
      have e2 : ∀ a, (∑ b, ∑ j ∈ univ.filter (fun j => φ j = a),
          ∑ k ∈ univ.filter (fun k => φ k = b), h j * B (φ j) (φ k) * h k) =
          ∑ j ∈ univ.filter (fun j => φ j = a), ∑ k, h j * B (φ j) (φ k) * h k := by
        intro a
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        exact sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := φ) (fun _ _ => mem_univ _)
          (fun k => h j * B (φ j) (φ k) * h k)
      simp only [e2]
      exact (sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := φ) (fun _ _ => mem_univ _)
        (fun j => ∑ k, h j * B (φ j) (φ k) * h k)).symm

/-- For `N ≤ 4` the trial matrix is dominated entrywise by the eight-coordinate matrix. -/
theorem small_entry {b r R c M a : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r ∧ r ≤ 1)
    (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4) (ha : 0 ≤ a)
    (S : Finset J) (o : Out) (hN : cnt o = S.card) (h4 : S.card ≤ 4) (φ : J → Fin 8)
    (hZ : ∀ j, zeta S j = succ o (φ j)) (hinj : ∀ j k, φ j = φ k → φ j ≠ 7 → j = k)
    (j k : J) : Rtr b r R c M a S j k ≤ ent b r R c M a o (φ j) (φ k) := by
  unfold Rtr ent chg len
  have h5 : ¬ (5 ≤ cnt o) := by omega
  simp only [h5, ↓reduceIte]
  rw [hN, ← hZ j, ← hZ k]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    exact h1 (hinj j k (not_not.mp (not_or.mp h2).1) (not_or.mp h2).2)
  · nlinarith [mul_nonneg hb (charge_nonneg (M := M) hr hR hc ha (2 + S.card - zeta S j - zeta S k))]
  · exact le_rfl

/-- The pair charge at counts at least five. -/
theorem charge_big {r R c M a : ℝ} {n : ℕ} (hn : 5 ≤ n) :
    Single.charge r R c M a n = (1:ℝ) / (n + 3 * (n % 2 : ℕ)) := by
  unfold Single.charge Single.pairCharge
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem charge_seven {r R c M a : ℝ} {n : ℕ} (hn : 7 ≤ n) :
    Single.charge r R c M a n ≤ 1/8 := by
  rw [charge_big (by omega)]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h8 : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
    rw [h]; push_cast
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  · have h7 : (7:ℝ) ≤ n := by exact_mod_cast hn
    rw [h]; push_cast
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

theorem charge_big_nonneg {r R c M a : ℝ} {n : ℕ} (hn : 5 ≤ n) :
    0 ≤ Single.charge r R c M a n := by
  rw [charge_big hn]; positivity

/-- The numerical step of `big_pairs`. -/
theorem big_numeric {r R c M a x D : ℝ} {N : ℕ} (hN : 5 ≤ N) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hD0 : 0 ≤ D) (hD : x^2 ≤ N * D) :
    Single.charge r R c M a N * x^2 + 2 * Single.charge r R c M a (N+1) * x * (1 - x) +
      Single.charge r R c M a (N+2) * (1 - x)^2 - Single.charge r R c M a N * D ≤ 5/36 := by
  have h1x : 0 ≤ 1 - x := by linarith
  rcases (show N = 5 ∨ N = 6 ∨ 7 ≤ N by omega) with h | h | h
  · subst h
    rw [charge_big (by norm_num), charge_big (by norm_num), charge_big (by norm_num)]
    norm_num at hD ⊢
    nlinarith [sq_nonneg (x - 1/2)]
  · subst h
    rw [charge_big (by norm_num), charge_big (by norm_num), charge_big (by norm_num)]
    norm_num at hD ⊢
    nlinarith [mul_nonneg hx0 h1x, mul_nonneg h1x h1x]
  · have c0 := charge_seven (r := r) (R := R) (c := c) (M := M) (a := a) h
    have c1 := charge_seven (r := r) (R := R) (c := c) (M := M) (a := a) (n := N+1) (by omega)
    have c2 := charge_seven (r := r) (R := R) (c := c) (M := M) (a := a) (n := N+2) (by omega)
    have d0 := charge_big_nonneg (r := r) (R := R) (c := c) (M := M) (a := a) (n := N) (by omega)
    have e1 : Single.charge r R c M a N * x^2 ≤ 1/8 * x^2 :=
      mul_le_mul_of_nonneg_right c0 (sq_nonneg x)
    have e2 : Single.charge r R c M a (N+1) * (x * (1 - x)) ≤ 1/8 * (x * (1 - x)) :=
      mul_le_mul_of_nonneg_right c1 (mul_nonneg hx0 h1x)
    have e3 : Single.charge r R c M a (N+2) * (1 - x)^2 ≤ 1/8 * (1 - x)^2 :=
      mul_le_mul_of_nonneg_right c2 (sq_nonneg _)
    have e4 : 0 ≤ Single.charge r R c M a N * D := mul_nonneg d0 hD0
    nlinarith

/-- At `N ≥ 5` the pair part is at most `5/36` for every weight vector of sum one. -/
theorem big_pairs {r R c M a : ℝ} (h : J → ℝ) (hh : ∀ j, 0 ≤ h j) (hs : ∑ j, h j = 1)
    (S : Finset J) (hN : 5 ≤ S.card) :
    ∑ j, ∑ k, h j * (if j ≠ k then
      Single.charge r R c M a (2 + S.card - zeta S j - zeta S k) else 0) * h k ≤ 5/36 := by
  set N := S.card with hNdef
  set cS := Single.charge r R c M a N
  set cM := Single.charge r R c M a (N+1)
  set cU := Single.charge r R c M a (N+2)
  set W : J → J → ℝ := fun j k => cS * zr S j * zr S k +
    cM * (zr S j * (1 - zr S k) + (1 - zr S j) * zr S k) + cU * (1 - zr S j) * (1 - zr S k)
    with hWdef
  have hW : ∀ j k, Single.charge r R c M a (2 + N - zeta S j - zeta S k) = W j k := by
    intro j k
    simp only [hWdef, zeta, zr]
    by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;> simp only [hj, hk, if_true, if_false]
    · rw [show 2 + N - 1 - 1 = N by omega]; ring
    · rw [show 2 + N - 1 - 0 = N + 1 by omega]; ring
    · rw [show 2 + N - 0 - 1 = N + 1 by omega]; ring
    · rw [show 2 + N - 0 - 0 = N + 2 by omega]; ring
  have hsplit : ∀ j k, h j * (if j ≠ k then
      Single.charge r R c M a (2 + N - zeta S j - zeta S k) else 0) * h k =
      h j * W j k * h k - (if j = k then h j * W j k * h k else 0) := by
    intro j k
    rw [hW]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  simp only [hsplit, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
  set x := ∑ j, h j * zr S j with hx
  have hy : ∑ j, h j * (1 - zr S j) = 1 - x := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hs, hx]
  have hfull : ∑ j, ∑ k, h j * W j k * h k =
      cS * (x * x) + cM * (x * (1 - x) + (1 - x) * x) + cU * ((1 - x) * (1 - x)) := by
    rw [← hy, hx]
    simp only [sum_mul_sum]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [hWdef]; ring
  have hxS : x = ∑ j ∈ S, h j := by
    rw [hx]; simp only [zr, mul_ite, mul_one, mul_zero]; rw [sum_ite_mem, univ_inter]
  have hz01 : ∀ j, zr S j * zr S j = zr S j := fun j => by unfold zr; split_ifs <;> norm_num
  have hdiag : ∑ j, h j * W j j * h j =
      cS * ∑ j, h j^2 * zr S j + cU * ∑ j, h j^2 * (1 - zr S j) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [hWdef, zr]
    split_ifs <;> ring
  have hDS : ∑ j, h j^2 * zr S j = ∑ j ∈ S, h j^2 := by
    simp only [zr, mul_ite, mul_one, mul_zero]; rw [sum_ite_mem, univ_inter]
  have hz0 : ∀ j, 0 ≤ zr S j := fun j => by unfold zr; split_ifs <;> norm_num
  have hz1 : ∀ j, zr S j ≤ 1 := fun j => by unfold zr; split_ifs <;> norm_num
  have hU0 : 0 ≤ ∑ j, h j^2 * (1 - zr S j) :=
    sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (by linarith [hz1 j])
  have hcU : 0 ≤ cU := charge_big_nonneg (by omega)
  have hx0 : 0 ≤ x := by rw [hxS]; exact sum_nonneg fun j _ => hh j
  have hx1 : x ≤ 1 := by
    rw [← hs, hx]; exact sum_le_sum fun j _ => by nlinarith [hh j, hz1 j]
  have hCS : x^2 ≤ N * ∑ j ∈ S, h j^2 := by
    rw [hxS]
    have := sum_mul_sq_le_sq_mul_sq S h (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at this
    linarith
  have hD0 : 0 ≤ ∑ j ∈ S, h j^2 := sum_nonneg fun j _ => sq_nonneg _
  rw [hfull, hdiag, hDS]
  have := big_numeric (r := r) (R := R) (c := c) (M := M) (a := a) hN hx0 hx1 hD0 hCS
  nlinarith [mul_nonneg hcU hU0]

/-- At `N ≥ 5` every length charge is at most `ℓ₅(r)`. -/
theorem length_big {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) {n : ℕ} (hn : 5 ≤ n) :
    Single.lengthCharge r n ≤ Single.lengthCharge r 5 := by
  unfold Single.lengthCharge
  push_cast
  have h5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hp : r ^ n ≤ r ^ 5 := pow_le_pow_of_le_one hr.1 hr.2 hn
  have hp0 : 0 ≤ r ^ n := pow_nonneg hr.1 n
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  have := mul_le_mul_of_nonneg_left h5 (pow_nonneg hr.1 5)
  nlinarith

theorem big_lengths {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (h : J → ℝ) (hh : ∀ j, 0 ≤ h j)
    (hs : ∑ j, h j = 1) (S : Finset J) (hN : 5 ≤ S.card) :
    ∑ j, h j * Single.lengthCharge r (1 + S.card - zeta S j) ≤ Single.lengthCharge r 5 := by
  calc ∑ j, h j * Single.lengthCharge r (1 + S.card - zeta S j)
      ≤ ∑ j, h j * Single.lengthCharge r 5 := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (length_big hr (by unfold zeta; split_ifs <;> omega)) (hh j)
    _ = Single.lengthCharge r 5 := by rw [← sum_mul, hs, one_mul]

/-- At `N ≥ 5`: `hᵀ R h ≤ 5b/36 + ℓ₅(r)`. -/
theorem big_form {b r R c M a : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r ∧ r ≤ 1) (h : J → ℝ)
    (hh : ∀ j, 0 ≤ h j) (hs : ∑ j, h j = 1) (S : Finset J) (hN : 5 ≤ S.card) :
    ∑ j, ∑ k, h j * Rtr b r R c M a S j k * h k ≤ b * (5/36) + Single.lengthCharge r 5 := by
  have e : ∑ j, ∑ k, h j * Rtr b r R c M a S j k * h k =
      b * (∑ j, ∑ k, h j * (if j ≠ k then
        Single.charge r R c M a (2 + S.card - zeta S j - zeta S k) else 0) * h k) +
      ∑ j, h j * Single.lengthCharge r (1 + S.card - zeta S j) := by
    have hl : ∑ j, ∑ k, h j * ((Single.lengthCharge r (1 + S.card - zeta S j) +
        Single.lengthCharge r (1 + S.card - zeta S k)) / 2) * h k =
        ∑ j, h j * Single.lengthCharge r (1 + S.card - zeta S j) := by
      have hsym : ∑ j, ∑ k, h j * Single.lengthCharge r (1 + S.card - zeta S k) * h k =
          ∑ j, ∑ k, h j * Single.lengthCharge r (1 + S.card - zeta S j) * h k := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
      have h2 : ∑ j, ∑ k, h j * Single.lengthCharge r (1 + S.card - zeta S j) * h k =
          ∑ j, h j * Single.lengthCharge r (1 + S.card - zeta S j) := by
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_sum, hs, mul_one]
      calc ∑ j, ∑ k, h j * ((Single.lengthCharge r (1 + S.card - zeta S j) +
            Single.lengthCharge r (1 + S.card - zeta S k)) / 2) * h k
          = (∑ j, ∑ k, h j * Single.lengthCharge r (1 + S.card - zeta S j) * h k +
              ∑ j, ∑ k, h j * Single.lengthCharge r (1 + S.card - zeta S k) * h k) / 2 := by
            rw [← sum_add_distrib, sum_div]
            refine sum_congr rfl fun j _ => ?_
            rw [← sum_add_distrib, sum_div]
            exact sum_congr rfl fun k _ => by ring
        _ = _ := by rw [hsym, h2]; ring
    rw [← hl, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by unfold Rtr; ring
  rw [e]
  have := big_pairs (r := r) (R := R) (c := c) (M := M) (a := a) h hh hs S hN
  have := big_lengths hr h hh hs S hN
  nlinarith

/-- The eight-coordinate form at an outcome with at least five successes. -/
theorem form_big {b r R c M a : ℝ} (o : Out) (h5 : 5 ≤ cnt o) (z : Fin 8 → ℝ)
    (hz : ∑ j, z j = 1) : form b r R c M a o z = b * (5/36) + Single.lengthCharge r 5 := by
  set C := b * (5/36) + Single.lengthCharge r 5
  calc form b r R c M a o z = ∑ j, ∑ k, C * (u z j * u z k) := by
        unfold form ent chg len
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        simp only [h5, ↓reduceIte]; ring
    _ = C * ((∑ j, u z j) * (∑ k, u z k)) := by
        rw [sum_mul_sum, mul_sum]
        exact sum_congr rfl fun j _ => by rw [mul_sum]
    _ = C := by rw [u_sum, hz]; ring

/-- One outcome: the trial form is at most the eight-coordinate form, when `Bz` are the pooled
weights and the outcome is consistent with the prefix structure. -/
theorem outcome_le_form {b r R c M a : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r ∧ r ≤ 1)
    (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4) (ha : 0 ≤ a)
    (h : J → ℝ) (hh : ∀ j, 0 ≤ h j) (hs : ∑ j, h j = 1) (S : Finset J) (o : Out)
    (φ : J → Fin 8) (z : Fin 8 → ℝ)
    (hu : ∀ i, u z i = ∑ j ∈ univ.filter (fun j => φ j = i), h j)
    (hsmall : S.card ≤ 4 → cnt o = S.card ∧ ∀ j, zeta S j = succ o (φ j))
    (hbig : 5 ≤ S.card → 5 ≤ cnt o)
    (hinj : ∀ j k, φ j = φ k → φ j ≠ 7 → j = k) :
    ∑ j, ∑ k, h j * Rtr b r R c M a S j k * h k ≤ form b r R c M a o z := by
  have hz : ∑ i, z i = 1 := by
    rw [← u_sum, ← hs]
    simp only [hu]
    exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  rcases le_or_gt S.card 4 with h4 | h5
  · obtain ⟨hN, hZ⟩ := hsmall h4
    calc ∑ j, ∑ k, h j * Rtr b r R c M a S j k * h k
        ≤ ∑ i, ∑ i', (∑ j ∈ univ.filter (fun j => φ j = i), h j) * ent b r R c M a o i i' *
            (∑ k ∈ univ.filter (fun k => φ k = i'), h k) :=
          pool_le φ h hh _ _ (small_entry hb hr hR hc ha S o hN h4 φ hZ hinj)
      _ = form b r R c M a o z := by
          unfold form; simp only [hu]
  · rw [form_big o (hbig (by omega)) z hz]
    exact big_form hb hr h hh hs S (by omega)

/-- Averaging over a law consistent with the prefix structure (one fixed order of the prefix
coupling): `E[hᵀ R h] ≤ zᵀ E[BᵀR B] z`. -/
theorem avg_le_qf {Ω : Type} [Fintype Ω] (p : Law Ω) {d q2 q3 : ℝ} {py : Fin 6 → ℝ}
    {b r R c M a : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r ∧ r ≤ 1)
    (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4) (ha : 0 ≤ a)
    (h : J → ℝ) (hh : ∀ j, 0 ≤ h j) (hs : ∑ j, h j = 1) (S : Ω → Finset J) (o : Ω → Out)
    (φ : J → Fin 8) (z : Fin 8 → ℝ)
    (hu : ∀ i, u z i = ∑ j ∈ univ.filter (fun j => φ j = i), h j)
    (hinj : ∀ j k, φ j = φ k → φ j ≠ 7 → j = k)
    (hsmall : ∀ ω, (S ω).card ≤ 4 →
      cnt (o ω) = (S ω).card ∧ ∀ j, zeta (S ω) j = succ (o ω) (φ j))
    (hbig : ∀ ω, 5 ≤ (S ω).card → 5 ≤ cnt (o ω))
    (hlaw : ∀ o', p.avg (fun ω => if o ω = o' then (1:ℝ) else 0) = pr d q2 q3 py o') :
    p.avg (fun ω => ∑ j, ∑ k, h j * Rtr b r R c M a (S ω) j k * h k) ≤
      qf d q2 q3 py b r R c M a z := by
  have e : ∀ ω, form b r R c M a (o ω) z =
      ∑ o', form b r R c M a o' z * (if o ω = o' then (1:ℝ) else 0) := by
    intro ω; simp only [mul_ite, mul_one, mul_zero]; rw [sum_ite_eq]; simp
  calc p.avg (fun ω => ∑ j, ∑ k, h j * Rtr b r R c M a (S ω) j k * h k)
      ≤ p.avg (fun ω => form b r R c M a (o ω) z) := p.avg_mono fun ω =>
        outcome_le_form hb hr hR hc ha h hh hs (S ω) (o ω) φ z hu (hsmall ω) (hbig ω) hinj
    _ = p.avg (fun ω => ∑ o', form b r R c M a o' z * (if o ω = o' then (1:ℝ) else 0)) :=
        congrArg p.avg (funext e)
    _ = ∑ o', p.avg (fun ω => form b r R c M a o' z * (if o ω = o' then (1:ℝ) else 0)) :=
        p.avg_sum _ _
    _ = ∑ o', pr d q2 q3 py o' * form b r R c M a o' z :=
        sum_congr rfl fun o' _ => by rw [p.avg_smul, hlaw]; ring
    _ = qf d q2 q3 py b r R c M a z := rfl

end Reservations.Exterior.EightCoord
