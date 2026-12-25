import Reservations.MatrixCorner

/-!
# The matrix test at `r = 0` from the success count

`MatrixCorner.lean` proves (ext:matrix) at its tightest point on a box of side `1/4000`: the main
outcome has quadratic form at most `(Σz)²/4` and every other outcome at most `(Σz)²/2`. Here every
outcome is bounded by its number of successes `N` alone:

* `N ≥ 3`: all pair charges have index at least three, hence are at most `1/4`
  (`charge_le_quarter`), and the form is at most `(Σz)²/4`;
* `N = 2`: the successful pair pays `1/2` and the diagonal of its two coordinates nothing, so the
  majorant `W2` gives `(Σz)²/4 − (t_a − t_b)²/4 ≤ (Σz)²/4`;
* `N = 1`: the successful coordinate pairs at `1/2` with every other one and the rest at most `1/4`,
  so the majorant `W1` gives `(Σz)²/3 − (3/4)(t_a − Σz/3)² ≤ (Σz)²/3`;
* `N = 0`: `(Σz)²/2` (`form_le_half`).

Hence `qf ≤ countBound · (Σz)²` with `countBound = 1/4 + P(N=1)/12 + P(N=0)/4` (`qf_le_count`,
`countBound_eq`). The test is affine in `b`; at `b = 0` it always holds (`count_A`), and at `b = 1`
it reduces to the scalar polynomial condition `p·M·countBound ≤ p(1 − P₀) − 0.499·M`
(`count_test`, `wide_box`). So on the whole region where that condition holds — by numerical
sampling about 81% of the dense range of the mixed `r = 0` table with `Y = Bin(1, s)`, including
a neighbourhood of the tightest corner — the matrix test needs no box certificate at all, only the
scalar condition in `(d, w, a, s)`.
-/
noncomputable section
namespace Reservations.Exterior.MatrixCorner
open Finset
set_option maxHeartbeats 8000000

/-- Pair charges of index at least three are at most `1/4` at `r = 0`. -/
theorem charge_le_quarter {M : ℝ} (hM : 0 ≤ M) {n : ℕ} (hn : 3 ≤ n) :
    Single.charge 0 (11/40) (1/20) M 1 n ≤ 1/4 := by
  unfold Single.charge
  split_ifs with h3 h4
  · unfold Single.d3 Single.three
    have ht1 : max 0 (min M 1.75 - 1) ≤ 0.75 := max_le (by norm_num) (by
      have := min_le_right M (1.75:ℝ); linarith)
    have ht0 : 0 ≤ max 0 (min M 1.75 - 1) := le_max_left _ _
    nlinarith
  · unfold Single.d4 Single.price4 Single.four Single.unspent
    have hf1 : max 0 (min M 2.60 - 2) ≤ 0.6 := max_le (by norm_num) (by
      have := min_le_right M (2.60:ℝ); linarith)
    have hf0 : 0 ≤ max 0 (min M 2.60 - 2) := le_max_left _ _
    have hu0 : max 0 (min M 2 - 1 - 1) = 0 := by
      apply max_eq_left
      have := min_le_right M (2:ℝ); linarith
    rw [hu0]
    set f := 4 - max 0 (min M 2.60 - 2) with hfdef
    have hfpos : 0 < f := by linarith
    have hq : (f - 0)^2/(16*f) = f/16 := by field_simp; ring
    rw [hq]
    nlinarith
  · unfold Single.pairCharge
    split_ifs with h2
    · omega
    · have h5 : 5 ≤ n := by omega
      have hn' : (5:ℝ) ≤ n := by exact_mod_cast h5
      have hm : (0:ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [div_le_iff₀ (by positivity)]
      nlinarith

/-- `charge_le_quarter` in `simp` normal form. -/
theorem charge_le_quarter' {M : ℝ} (hM : 0 ≤ M) {n : ℕ} (hn : 3 ≤ n) :
    Single.charge 0 (11/40) 20⁻¹ M 1 n ≤ 4⁻¹ := by
  simpa using charge_le_quarter hM hn

/-- `charge_bounds` in `simp` normal form. -/
theorem charge_le_half' {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    Single.charge 0 (11/40) 20⁻¹ M 1 n ≤ 2⁻¹ := by
  simpa using (charge_bounds hM n).2

theorem charge_le_of_three {M c : ℝ} (hM : 0 ≤ M) {n : ℕ} (hn : 3 ≤ n) (hc : 4⁻¹ ≤ c) :
    Single.charge 0 (11/40) 20⁻¹ M 1 n ≤ c := (charge_le_quarter' hM hn).trans hc

theorem charge_le_of_half {M c : ℝ} (hM : 0 ≤ M) (n : ℕ) (hc : 2⁻¹ ≤ c) :
    Single.charge 0 (11/40) 20⁻¹ M 1 n ≤ c := (charge_le_half' hM n).trans hc

theorem ind_le (t : Bool) : ind t ≤ 1 := by cases t <;> simp [ind]

theorem succ_le_one (o : Out) (j : Fin 8) : succ o j ≤ 1 := by
  unfold succ
  split_ifs
  · exact ind_le _
  · exact ind_le _
  · exact ind_le _
  · exact ind_le _
  · omega

/-- The quadratic form of a majorant. -/
def mform (W : Fin 8 → Fin 8 → ℝ) (z : Fin 8 → ℝ) : ℝ := ∑ j, ∑ k, u z j * W j k * u z k

theorem form_le_mform {M : ℝ} {o : Out} {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j)
    {W : Fin 8 → Fin 8 → ℝ} (hW : ∀ j k, V M o j k ≤ W j k) : form M o z ≤ mform W z := by
  unfold form mform
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  have hj := u_nonneg hz j
  have hk := u_nonneg hz k
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW j k) hj) hk

/-- Constant majorant `1/4`. -/
theorem mform_quarter (z : Fin 8 → ℝ) :
    mform (fun _ _ => 1/4) z = (1/4) * (∑ j, z j)^2 := by
  unfold mform
  rw [← u_sum z, sq, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- **At least three successes.** -/
theorem form_le_three {M : ℝ} (hM : 0 ≤ M) {o : Out} (ho : 3 ≤ cnt o) {z : Fin 8 → ℝ}
    (hz : ∀ j, 0 ≤ z j) : form M o z ≤ (1/4) * (∑ j, z j)^2 := by
  rw [← mform_quarter]
  refine form_le_mform hz fun j k => ?_
  unfold V
  split_ifs
  · apply charge_le_quarter hM
    have hj := succ_le_one o j
    have hk := succ_le_one o k
    omega
  · norm_num

/-- The majorant for two successes `a ≠ b`. -/
def W2 (a b : Fin 8) (j k : Fin 8) : ℝ :=
  if (j = a ∧ k = a) ∨ (j = b ∧ k = b) then 0
  else if (j = a ∧ k = b) ∨ (j = b ∧ k = a) then 1/2 else 1/4

/-- The majorant for one success `a`. -/
def W1 (a : Fin 8) (j k : Fin 8) : ℝ :=
  if j = a ∧ k = a then 0 else if j = a ∨ k = a then 1/2 else 1/4

theorem W2_le (z : Fin 8 → ℝ) (a b : Fin 8)
    (h : mform (W2 a b) z = (1/4) * (∑ j, u z j)^2 - (1/4) * (u z a - u z b)^2) :
    mform (W2 a b) z ≤ (1/4) * (∑ j, z j)^2 := by
  rw [h, u_sum]
  nlinarith [sq_nonneg (u z a - u z b)]

theorem W1_le (z : Fin 8 → ℝ) (a : Fin 8)
    (h : mform (W1 a) z = (1/3) * (∑ j, u z j)^2 - (3/4) * (u z a - (∑ j, u z j)/3)^2) :
    mform (W1 a) z ≤ (1/3) * (∑ j, z j)^2 := by
  rw [h, u_sum]
  nlinarith [sq_nonneg (u z a - (∑ j, z j)/3)]

theorem W2_01 (z : Fin 8 → ℝ) :
    mform (W2 0 1) z = (1/4) * (∑ j, u z j)^2 - (1/4) * (u z 0 - u z 1)^2 := by
  simp [mform, W2, Fin.sum_univ_eight]; ring
theorem W2_02 (z : Fin 8 → ℝ) :
    mform (W2 0 2) z = (1/4) * (∑ j, u z j)^2 - (1/4) * (u z 0 - u z 2)^2 := by
  simp [mform, W2, Fin.sum_univ_eight]; ring
theorem W2_03 (z : Fin 8 → ℝ) :
    mform (W2 0 3) z = (1/4) * (∑ j, u z j)^2 - (1/4) * (u z 0 - u z 3)^2 := by
  simp [mform, W2, Fin.sum_univ_eight]; ring
theorem W2_12 (z : Fin 8 → ℝ) :
    mform (W2 1 2) z = (1/4) * (∑ j, u z j)^2 - (1/4) * (u z 1 - u z 2)^2 := by
  simp [mform, W2, Fin.sum_univ_eight]; ring
theorem W2_13 (z : Fin 8 → ℝ) :
    mform (W2 1 3) z = (1/4) * (∑ j, u z j)^2 - (1/4) * (u z 1 - u z 3)^2 := by
  simp [mform, W2, Fin.sum_univ_eight]; ring
theorem W2_23 (z : Fin 8 → ℝ) :
    mform (W2 2 3) z = (1/4) * (∑ j, u z j)^2 - (1/4) * (u z 2 - u z 3)^2 := by
  simp [mform, W2, Fin.sum_univ_eight]; ring

theorem W1_0 (z : Fin 8 → ℝ) :
    mform (W1 0) z = (1/3) * (∑ j, u z j)^2 - (3/4) * (u z 0 - (∑ j, u z j)/3)^2 := by
  simp [mform, W1, Fin.sum_univ_eight]; ring
theorem W1_1 (z : Fin 8 → ℝ) :
    mform (W1 1) z = (1/3) * (∑ j, u z j)^2 - (3/4) * (u z 1 - (∑ j, u z j)/3)^2 := by
  simp [mform, W1, Fin.sum_univ_eight]; ring
theorem W1_2 (z : Fin 8 → ℝ) :
    mform (W1 2) z = (1/3) * (∑ j, u z j)^2 - (3/4) * (u z 2 - (∑ j, u z j)/3)^2 := by
  simp [mform, W1, Fin.sum_univ_eight]; ring
theorem W1_3 (z : Fin 8 → ℝ) :
    mform (W1 3) z = (1/3) * (∑ j, u z j)^2 - (3/4) * (u z 3 - (∑ j, u z j)/3)^2 := by
  simp [mform, W1, Fin.sum_univ_eight]; ring

/-- The bound by the number of successes. -/
def lamOf (N : ℕ) : ℝ := if N = 0 then 1/2 else if N = 1 then 1/3 else 1/4

/-- Tactic block shared by the concrete outcomes: every entry is `0`, a charge of index two
(at most `1/2`) or a charge of index at least three (at most `1/4`). -/
macro "entry_bound" hM:term : tactic =>
  `(tactic| (intro j k; fin_cases j <;> fin_cases k <;>
      simp [V, W2, W1, cnt, succ, ind] <;>
      first
        | ((refine charge_le_of_three $hM ?_ ?_ <;> norm_num) <;> done)
        | ((refine charge_le_of_half $hM _ ?_ <;> norm_num) <;> done)
        | (norm_num; done)))

/-- **Every outcome, by its number of successes.** -/
theorem form_le_count {M : ℝ} (hM : 0 ≤ M) (o : Out) {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) :
    form M o z ≤ lamOf (cnt o) * (∑ j, z j)^2 := by
  obtain ⟨a1, a2, a3, a4⟩ := o
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4
  · rw [show cnt (false,false,false,false) = 0 from rfl, show lamOf 0 = 1/2 by norm_num [lamOf]]
    exact form_le_half hM _ hz
  · rw [show cnt (false,false,false,true) = 1 from rfl, show lamOf 1 = 1/3 by norm_num [lamOf]]
    exact (form_le_mform (W := W1 3) hz (by entry_bound hM)).trans (W1_le z 3 (W1_3 z))
  · rw [show cnt (false,false,true,false) = 1 from rfl, show lamOf 1 = 1/3 by norm_num [lamOf]]
    exact (form_le_mform (W := W1 2) hz (by entry_bound hM)).trans (W1_le z 2 (W1_2 z))
  · rw [show cnt (false,false,true,true) = 2 from rfl, show lamOf 2 = 1/4 by norm_num [lamOf]]
    exact (form_le_mform (W := W2 2 3) hz (by entry_bound hM)).trans (W2_le z 2 3 (W2_23 z))
  · rw [show cnt (false,true,false,false) = 1 from rfl, show lamOf 1 = 1/3 by norm_num [lamOf]]
    exact (form_le_mform (W := W1 1) hz (by entry_bound hM)).trans (W1_le z 1 (W1_1 z))
  · rw [show cnt (false,true,false,true) = 2 from rfl, show lamOf 2 = 1/4 by norm_num [lamOf]]
    exact (form_le_mform (W := W2 1 3) hz (by entry_bound hM)).trans (W2_le z 1 3 (W2_13 z))
  · rw [show cnt (false,true,true,false) = 2 from rfl, show lamOf 2 = 1/4 by norm_num [lamOf]]
    exact (form_le_mform (W := W2 1 2) hz (by entry_bound hM)).trans (W2_le z 1 2 (W2_12 z))
  · rw [show cnt (false,true,true,true) = 3 from rfl, show lamOf 3 = 1/4 by norm_num [lamOf]]
    exact form_le_three hM (by decide) hz
  · rw [show cnt (true,false,false,false) = 1 from rfl, show lamOf 1 = 1/3 by norm_num [lamOf]]
    exact (form_le_mform (W := W1 0) hz (by entry_bound hM)).trans (W1_le z 0 (W1_0 z))
  · rw [show cnt (true,false,false,true) = 2 from rfl, show lamOf 2 = 1/4 by norm_num [lamOf]]
    exact (form_le_mform (W := W2 0 3) hz (by entry_bound hM)).trans (W2_le z 0 3 (W2_03 z))
  · rw [show cnt (true,false,true,false) = 2 from rfl, show lamOf 2 = 1/4 by norm_num [lamOf]]
    exact (form_le_mform (W := W2 0 2) hz (by entry_bound hM)).trans (W2_le z 0 2 (W2_02 z))
  · rw [show cnt (true,false,true,true) = 3 from rfl, show lamOf 3 = 1/4 by norm_num [lamOf]]
    exact form_le_three hM (by decide) hz
  · rw [show cnt (true,true,false,false) = 2 from rfl, show lamOf 2 = 1/4 by norm_num [lamOf]]
    exact (form_le_mform (W := W2 0 1) hz (by entry_bound hM)).trans (W2_le z 0 1 (W2_01 z))
  · rw [show cnt (true,true,false,true) = 3 from rfl, show lamOf 3 = 1/4 by norm_num [lamOf]]
    exact form_le_three hM (by decide) hz
  · rw [show cnt (true,true,true,false) = 3 from rfl, show lamOf 3 = 1/4 by norm_num [lamOf]]
    exact form_le_three hM (by decide) hz
  · rw [show cnt (true,true,true,true) = 4 from rfl, show lamOf 4 = 1/4 by norm_num [lamOf]]
    exact form_le_three hM (by decide) hz

/-- The count bound: `∑_o P(o)·lamOf(N(o))`. -/
def countBound (d q2 q3 s : ℝ) : ℝ := ∑ o, pr d q2 q3 s o * lamOf (cnt o)

/-- **The form from the count law.** -/
theorem qf_le_count {d q2 q3 s M : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1)
    (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) (hM : 0 ≤ M) {z : Fin 8 → ℝ}
    (hz : ∀ j, 0 ≤ z j) :
    qf d q2 q3 s M z ≤ countBound d q2 q3 s * (∑ j, z j)^2 := by
  unfold qf countBound
  rw [sum_mul]
  refine sum_le_sum fun o _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (form_le_count hM o hz) (pr_nonneg hd h2 h3 hs o)

/-- `countBound = 1/4 + P(N=1)/12 + P(N=0)/4`. -/
theorem countBound_eq (d q2 q3 s : ℝ) :
    countBound d q2 q3 s = 1/4 +
      ((1-d)*(1-q2)*(1-q3)*(1-s) + d*q2*(1-q3)*(1-s) + d*(1-q2)*q3*(1-s) +
        d*(1-q2)*(1-q3)*s)/12 + d*(1-q2)*(1-q3)*(1-s)/4 := by
  simp [countBound, pr, lamOf, cnt, ind, Fintype.sum_prod_type]
  ring

/-- The test at `b = 0` always holds: `p(1 − P₀) ≥ M` when `p ≥ 1 + w + s`. -/
theorem count_A {d q2 q3 s p : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1)
    (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) (hp : 1 + q2 + q3 + s ≤ p) :
    1 + q2 + q3 + s - d ≤ p*(1 - d*(1-q2)*(1-q3)*(1-s)) := by
  have a0 : 0 ≤ 1 - q2 := by linarith
  have b0 : 0 ≤ 1 - q3 := by linarith
  have c0 : 0 ≤ 1 - s := by linarith
  have hprod : 0 ≤ (1-q2)*(1-q3)*(1-s) := by positivity
  have hle1 : (1-q2)*(1-q3)*(1-s) ≤ 1 := by
    have : (1-q2)*(1-q3) ≤ 1 := by nlinarith
    nlinarith
  have hexp : 1 + q2 + q3 + s ≤ (1+q2)*(1+q3)*(1+s) := by
    nlinarith [mul_nonneg h2.1 h3.1, mul_nonneg h2.1 hs.1, mul_nonneg h3.1 hs.1,
      mul_nonneg (mul_nonneg h2.1 h3.1) hs.1]
  have hsq : (1+q2)*(1+q3)*(1+s)*((1-q2)*(1-q3)*(1-s)) ≤ 1 := by
    have e : (1+q2)*(1+q3)*(1+s)*((1-q2)*(1-q3)*(1-s)) =
        (1-q2^2)*(1-q3^2)*(1-s^2) := by ring
    rw [e]
    have x1 : 0 ≤ 1 - q2^2 := by nlinarith
    have x2 : 0 ≤ 1 - q3^2 := by nlinarith
    have x3 : 0 ≤ 1 - s^2 := by nlinarith
    have y1 : 1 - q2^2 ≤ 1 := by nlinarith
    have y2 : 1 - q3^2 ≤ 1 := by nlinarith
    have y3 : 1 - s^2 ≤ 1 := by nlinarith
    have : (1-q2^2)*(1-q3^2) ≤ 1 := by nlinarith
    nlinarith [mul_nonneg x1 x2]
  have key : (1 + q2 + q3 + s)*((1-q2)*(1-q3)*(1-s)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hexp hprod).trans hsq
  have hP0 : d*(1-q2)*(1-q3)*(1-s) ≤ 1 := by
    have : d*((1-q2)*(1-q3)*(1-s)) ≤ 1*1 := mul_le_mul hd.2 hle1 hprod (by norm_num)
    nlinarith
  have h1P : 0 ≤ 1 - d*(1-q2)*(1-q3)*(1-s) := by linarith
  have hw0 : 0 ≤ 1 + q2 + q3 + s := by linarith
  calc 1 + q2 + q3 + s - d
      ≤ (1 + q2 + q3 + s)*(1 - d*(1-q2)*(1-q3)*(1-s)) := by
        have : d*((1 + q2 + q3 + s)*((1-q2)*(1-q3)*(1-s))) ≤ d*1 :=
          mul_le_mul_of_nonneg_left key hd.1
        nlinarith
    _ ≤ p*(1 - d*(1-q2)*(1-q3)*(1-s)) := mul_le_mul_of_nonneg_right hp h1P

/-- **The matrix test from the scalar count condition.** For any `b ∈ [0,1]`, the matrix of
(ext:matrix) at `r = 0` is nonnegative on the nonnegative orthant as soon as `p(1 − P₀) ≥ M` (the
test at `b = 0`) and `p·M·countBound ≤ p(1 − P₀) − 0.499·M` (the test at `b = 1`). -/
theorem count_test {d q2 q3 s p M b : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1)
    (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) (hM : 0 ≤ M) (hp : 0 ≤ p)
    (hb : 0 ≤ b ∧ b ≤ 1)
    (hA : M ≤ p*(1 - d*(1-q2)*(1-q3)*(1-s)))
    (hB : p*M*countBound d q2 q3 s ≤ p*(1 - d*(1-q2)*(1-q3)*(1-s)) - (499/1000)*M)
    {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) :
    0 ≤ (p*(1 - d*(1-q2)*(1-q3)*(1-s)) - M*(1 - (501/1000)*b)) * (∑ j, z j)^2 -
      p*M*b*qf d q2 q3 s M z := by
  have hq := qf_le_count hd h2 h3 hs hM hz
  set T := (∑ j, z j)^2 with hT
  have hT0 : 0 ≤ T := sq_nonneg _
  have hpMb : 0 ≤ p*M*b := mul_nonneg (mul_nonneg hp hM) hb.1
  have h1 : p*M*b*qf d q2 q3 s M z ≤ p*M*b*(countBound d q2 q3 s * T) :=
    mul_le_mul_of_nonneg_left hq hpMb
  set P := p*(1 - d*(1-q2)*(1-q3)*(1-s)) with hP
  have hA' : 0 ≤ (P - M)*T := mul_nonneg (by linarith) hT0
  have hB' : 0 ≤ (P - (499/1000)*M - p*M*countBound d q2 q3 s)*T := mul_nonneg (by linarith) hT0
  have e1 := mul_nonneg (sub_nonneg.mpr hb.2) hA'
  have e2 := mul_nonneg hb.1 hB'
  nlinarith [e1, e2, h1]

/-- **The test on the table's parameters.** With `q₂, q₃` from `(w, a)` as in `corner_box`,
`M = 1 + w + s − d` and `p = max(2, 1 + w + s)`, the matrix test holds for every `b ∈ [0,1]`
wherever the scalar condition `p·M·countBound ≤ p(1 − P₀) − 0.499·M` holds. -/
theorem wide_box {d w aa s b : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (hw : 0 ≤ w ∧ w ≤ 2)
    (ha : 0 ≤ aa ∧ aa ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) {z : Fin 8 → ℝ}
    (hz : ∀ j, 0 ≤ z j) :
    let q2 := (w + aa*min w (2-w))/2
    let q3 := (w - aa*min w (2-w))/2
    let M := 1 + w + s - d
    let p := max 2 (1 + w + s)
    let P0 := d*(1-q2)*(1-q3)*(1-s)
    let H := 1 - (501/1000)*b
    p*M*countBound d q2 q3 s ≤ p*(1 - P0) - (499/1000)*M →
      0 ≤ (p*(1 - P0) - M*H) * (∑ j, z j)^2 - p*M*b*qf d q2 q3 s M z := by
  intro q2 q3 M p P0 H hB
  have hm0 : 0 ≤ min w (2-w) := le_min hw.1 (by linarith)
  have hm1 : min w (2-w) ≤ w := min_le_left _ _
  have hm2 : min w (2-w) ≤ 2 - w := min_le_right _ _
  have hsp0 : 0 ≤ aa*min w (2-w) := mul_nonneg ha.1 hm0
  have hsp1 : aa*min w (2-w) ≤ min w (2-w) := by nlinarith
  have hq2 : 0 ≤ q2 ∧ q2 ≤ 1 := by
    constructor <;> simp only [q2] <;> linarith
  have hq3 : 0 ≤ q3 ∧ q3 ≤ 1 := by
    constructor <;> simp only [q3] <;> linarith
  have hsum : q2 + q3 = w := by simp only [q2, q3]; ring
  have hM : 0 ≤ M := by simp only [M]; linarith
  have hp1 : 1 + q2 + q3 + s ≤ p := by
    have e : 1 + q2 + q3 + s = 1 + w + s := by rw [← hsum]; ring
    rw [e]; exact le_max_right _ _
  have hp : 0 ≤ p := le_trans (by norm_num) (le_max_left 2 (1 + w + s))
  have hA : M ≤ p*(1 - d*(1-q2)*(1-q3)*(1-s)) := by
    have := count_A hd hq2 hq3 hs hp1
    simp only [M]
    linarith [hsum]
  exact count_test hd hq2 hq3 hs hM hp hb hA hB hz

end Reservations.Exterior.MatrixCorner
