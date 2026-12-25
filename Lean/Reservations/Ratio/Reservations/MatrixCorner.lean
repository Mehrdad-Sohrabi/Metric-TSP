import Reservations.HitMatrix

/-!
# A box certificate for (ext:matrix) at its tightest point

Feasibility test of a rigorous box certificate for the draft's matrix test (ext:matrix, Draft
lines 1296–1361) in its eight-coordinate form, at the `r = 0` endpoint of the mixed table
(`R = 11/40`, `c = 1/20`, `a = 1`, `β − γ = 0.501`). The tightest point found numerically is
trial 1 certain (`d = 0`), the next two trials with `w = q₂ + q₃ = 1` fully spread (`q₂ = 1`,
`q₃ = 0`) and no remaining trials, where `p = M = 2` and the test reads `2·d₄ = 1/2 ≤ 0.501`.

We take `Y = Bin(1, s)` (`k = 0`, `m = 1`) and prove the test on the box
`d, s ∈ [0, 1/4000]`, `w, a ∈ [3999/4000, 1]`, for every `b ∈ [0,1]`:
the matrix `[p(1 − P(N = 0)) − M H] 𝟙𝟙ᵀ − p M E[Bᵀ R B]` is nonnegative on the nonnegative orthant.
The pair charges are the project's `Single.charge` at `r = 0`.

The certificate has three steps, each closed by `norm_num`/`nlinarith`:
* the outcome with trials 1 and 2 successful and the others failing has a quadratic form at most
  `(Σz)²/4`, via the majorant `W` (`main_le`);
* every other outcome has a form at most `(Σz)²/2` (`form_le_half`), and their total probability is
  at most `4ε` on the box (`main_prob`);
* the scalar inequality, with `p ≤ 2 + ε`.
-/
noncomputable section
namespace Reservations.Exterior.MatrixCorner
open Finset
set_option maxHeartbeats 4000000

/-- An outcome of trials 1, 2, 3 and of the remaining count `Y ∈ {0,1}`. -/
abbrev Out := Bool × Bool × Bool × Bool

def ind (t : Bool) : ℕ := if t then 1 else 0

/-- The number of successes. -/
def cnt (o : Out) : ℕ := ind o.1 + ind o.2.1 + ind o.2.2.1 + ind o.2.2.2

/-- Successes of the eight coordinates: trials 1, 2, 3, the first remaining trial, three further
(inactive) remaining trials and the pooled coordinate. -/
def succ (o : Out) (j : Fin 8) : ℕ :=
  if j = 0 then ind o.1 else if j = 1 then ind o.2.1 else if j = 2 then ind o.2.2.1
  else if j = 3 then ind o.2.2.2 else 0

/-- The pair-charge matrix per unit `b` at `r = 0`; the pooled coordinate pays its diagonal as a
pair, the other diagonal entries are the length charges, which vanish at `r = 0`. -/
def V (M : ℝ) (o : Out) (j k : Fin 8) : ℝ :=
  if j ≠ k ∨ j = 7 then Single.charge 0 (11/40) (1/20) M 1 (2 + cnt o - succ o j - succ o k)
  else 0

/-- The eight weights `Bz`. -/
def u (z : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![z 0, z 1 + z 3/3, z 2 + z 3/3, z 3/3, z 4, z 5, z 6, z 7]

/-- The probability of an outcome. -/
def pr (d q2 q3 s : ℝ) (o : Out) : ℝ :=
  (if o.1 then 1 - d else d) * (if o.2.1 then q2 else 1 - q2) *
    (if o.2.2.1 then q3 else 1 - q3) * (if o.2.2.2 then s else 1 - s)

/-- The quadratic form of one outcome. -/
def form (M : ℝ) (o : Out) (z : Fin 8 → ℝ) : ℝ := ∑ j, ∑ k, u z j * V M o j k * u z k

/-- `zᵀ E[Bᵀ R B] z / b` at `r = 0`. -/
def qf (d q2 q3 s M : ℝ) (z : Fin 8 → ℝ) : ℝ := ∑ o, pr d q2 q3 s o * form M o z

/-- The main outcome: trials 1 and 2 succeed, trial 3 and the remaining trial fail. -/
def main : Out := (true, true, false, false)

theorem u_nonneg {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) (j : Fin 8) : 0 ≤ u z j := by
  have := hz 0; have := hz 1; have := hz 2; have := hz 3; have := hz 4; have := hz 5
  have := hz 6; have := hz 7
  fin_cases j <;> simp [u] <;> positivity

theorem u_sum (z : Fin 8 → ℝ) : ∑ j, u z j = ∑ j, z j := by
  simp [u, Fin.sum_univ_eight]
  ring

theorem pr_nonneg {d q2 q3 s : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1)
    (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) (o : Out) : 0 ≤ pr d q2 q3 s o := by
  obtain ⟨a, b, c, e⟩ := o
  unfold pr
  have h1 : 0 ≤ (if a then 1 - d else d) := by split <;> linarith
  have h2' : 0 ≤ (if b then q2 else 1 - q2) := by split <;> linarith
  have h3' : 0 ≤ (if c then q3 else 1 - q3) := by split <;> linarith
  have h4 : 0 ≤ (if e then s else 1 - s) := by split <;> linarith
  positivity

theorem pr_sum (d q2 q3 s : ℝ) : ∑ o, pr d q2 q3 s o = 1 := by
  simp [pr, Fintype.sum_prod_type]
  ring

/-- Every pair charge at `r = 0` lies in `[0, 1/2]` when `M ≥ 0`. -/
theorem charge_bounds {M : ℝ} (_hM : 0 ≤ M) (n : ℕ) :
    0 ≤ Single.charge 0 (11/40) (1/20) M 1 n ∧ Single.charge 0 (11/40) (1/20) M 1 n ≤ 1/2 := by
  unfold Single.charge
  split_ifs with h3 h4
  · -- d3 = R/2 + (1-3R) three/18 with three ∈ [2.25, 3]
    unfold Single.d3 Single.three
    have ht1 : max 0 (min M 1.75 - 1) ≤ 0.75 := max_le (by norm_num) (by
      have := min_le_right M (1.75:ℝ); linarith)
    have ht0 : 0 ≤ max 0 (min M 1.75 - 1) := le_max_left _ _
    constructor <;> nlinarith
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
    constructor <;> nlinarith
  · unfold Single.pairCharge
    split_ifs with h2
    · norm_num
    · constructor
      · positivity
      · rcases Nat.lt_or_ge n 2 with hn | hn
        · interval_cases n
          · simp
          · norm_num
        · have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
          have hm : (0:ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [div_le_iff₀ (by positivity)]
          have h2' : n ≠ 2 := h2
          have hn3 : (3:ℝ) ≤ n := by
            have : 3 ≤ n := by omega
            exact_mod_cast this
          nlinarith

theorem V_bounds {M : ℝ} (hM : 0 ≤ M) (o : Out) (j k : Fin 8) :
    0 ≤ V M o j k ∧ V M o j k ≤ 1/2 := by
  unfold V
  split_ifs
  · exact charge_bounds hM _
  · norm_num

/-- Every outcome's form is at most `(Σz)²/2`. -/
theorem form_le_half {M : ℝ} (hM : 0 ≤ M) (o : Out) {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) :
    form M o z ≤ (1/2) * (∑ j, z j)^2 := by
  calc form M o z = ∑ j, ∑ k, u z j * V M o j k * u z k := rfl
    _ ≤ ∑ j, ∑ k, u z j * (1/2) * u z k := by
        refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
        have hj := u_nonneg hz j
        have hk := u_nonneg hz k
        have hv := (V_bounds hM o j k).2
        have h1 := mul_le_mul_of_nonneg_left hv hj
        exact mul_le_mul_of_nonneg_right h1 hk
    _ = (1/2) * (∑ j, u z j)^2 := by
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        ring
    _ = (1/2) * (∑ j, z j)^2 := by rw [u_sum]

/-- The majorant of the main outcome's charges. -/
def W (j k : Fin 8) : ℝ :=
  if (j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1) then 0
  else if (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) then 1/2 else 1/4

theorem V_main_le {M : ℝ} (hM : 7/4 ≤ M) (_hM' : M ≤ 21/10) (j k : Fin 8) :
    V M main j k ≤ W j k := by
  have d3v : Single.d3 (11/40) M 1 = 51/320 := by
    unfold Single.d3 Single.three
    rw [min_eq_right (by norm_num; linarith), max_eq_right (by norm_num)]
    norm_num
  have d4v : Single.d4 (1/20) M 1 ≤ 1/4 := by
    have h := (charge_bounds (M := M) (by linarith) 4)
    unfold Single.d4 Single.price4 Single.four Single.unspent
    have hu0 : max 0 (min M 2 - 1 - 1) = 0 := by
      apply max_eq_left
      have := min_le_right M (2:ℝ); linarith
    rw [hu0]
    have hf0 : 0 ≤ max 0 (min M 2.60 - 2) := le_max_left _ _
    have hf1 : max 0 (min M 2.60 - 2) ≤ 0.6 := max_le (by norm_num) (by
      have := min_le_right M (2.60:ℝ); linarith)
    set f := 4 - max 0 (min M 2.60 - 2) with hfdef
    have hfpos : 0 < f := by linarith
    have hq : (f - 0)^2/(16*f) = f/16 := by field_simp; ring
    rw [hq]
    nlinarith
  have d4n : 0 ≤ Single.d4 (1/20) M 1 := by
    have h := (charge_bounds (M := M) (by linarith) 4)
    simpa [Single.charge] using h.1
  fin_cases j <;> fin_cases k <;>
    simp [V, W, main, cnt, succ, ind, Single.charge, Single.pairCharge, d3v] <;>
    first | (norm_num; done) | linarith

theorem W_form (t : Fin 8 → ℝ) :
    ∑ j, ∑ k, t j * W j k * t k = (1/4) * (∑ j, t j)^2 - (1/4) * (t 0 - t 1)^2 := by
  simp [W, Fin.sum_univ_eight]
  ring

/-- **The main outcome.** Its quadratic form is at most `(Σz)²/4`. -/
theorem main_le {M : ℝ} (hM : 7/4 ≤ M) (hM' : M ≤ 21/10) {z : Fin 8 → ℝ}
    (hz : ∀ j, 0 ≤ z j) : form M main z ≤ (1/4) * (∑ j, z j)^2 := by
  have h1 : form M main z ≤ ∑ j, ∑ k, u z j * W j k * u z k := by
    unfold form
    refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    have hj := u_nonneg hz j
    have hk := u_nonneg hz k
    have hv := V_main_le hM hM' j k
    have := mul_le_mul_of_nonneg_left hv hj
    nlinarith [mul_le_mul_of_nonneg_right this hk]
  rw [W_form, u_sum] at h1
  nlinarith [sq_nonneg (u z 0 - u z 1)]

/-- **All outcomes.** The form is at most `(1/4)(1 + (1 − P(main)))(Σz)²`. -/
theorem qf_le {d q2 q3 s M : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1)
    (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) (hM : 7/4 ≤ M) (hM' : M ≤ 21/10)
    {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) :
    qf d q2 q3 s M z ≤
      (1/4) * (1 + (1 - pr d q2 q3 s main)) * (∑ j, z j)^2 := by
  unfold qf
  rw [← add_sum_erase _ _ (mem_univ main)]
  have hm := main_le hM hM' hz
  have hpm := pr_nonneg hd h2 h3 hs main
  have hrest : ∑ o ∈ univ.erase main, pr d q2 q3 s o * form M o z ≤
      (∑ o ∈ univ.erase main, pr d q2 q3 s o) * ((1/2) * (∑ j, z j)^2) := by
    rw [sum_mul]
    refine sum_le_sum fun o _ => ?_
    exact mul_le_mul_of_nonneg_left (form_le_half (by linarith) o hz) (pr_nonneg hd h2 h3 hs o)
  have htot : ∑ o ∈ univ.erase main, pr d q2 q3 s o = 1 - pr d q2 q3 s main := by
    have := pr_sum d q2 q3 s
    rw [← add_sum_erase _ _ (mem_univ main)] at this
    linarith
  rw [htot] at hrest
  have hT : 0 ≤ (∑ j, z j)^2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hm hpm]

/-- The main outcome has probability at least `1 − 4ε` on the box. -/
theorem main_prob {d w aa s ε : ℝ} (hε : 0 ≤ ε ∧ ε ≤ 1/1000)
    (hd : 0 ≤ d ∧ d ≤ ε) (hw : 1 - ε ≤ w ∧ w ≤ 1) (ha : 1 - ε ≤ aa ∧ aa ≤ 1)
    (hs : 0 ≤ s ∧ s ≤ ε) :
    1 - 4*ε ≤ pr d (w*(1+aa)/2) (w*(1-aa)/2) s main := by
  unfold pr main
  simp only [ite_true, ite_false, Bool.false_eq_true]
  have hq2 : 1 - 3*ε/2 ≤ w*(1+aa)/2 := by nlinarith
  have hq2' : w*(1+aa)/2 ≤ 1 := by nlinarith
  have hq3 : w*(1-aa)/2 ≤ ε/2 := by nlinarith
  have hq3' : 0 ≤ w*(1-aa)/2 := by nlinarith
  set q2 := w*(1+aa)/2
  set q3 := w*(1-aa)/2
  -- (1-d) q2 (1-q3) (1-s) ≥ 1 - d - (1-q2) - q3 - s
  have a1 : 0 ≤ 1 - d := by linarith
  have a2 : 0 ≤ q2 := by linarith
  have a3 : 0 ≤ 1 - q3 := by linarith
  have a4 : 0 ≤ 1 - s := by linarith
  have b1 : 1 - d - (1 - q2) ≤ (1-d)*q2 := by nlinarith
  have hx : (1-d)*q2 ≤ 1 := by nlinarith
  have b2 : (1-d)*q2 - q3 ≤ (1-d)*q2*(1-q3) := by
    nlinarith [mul_nonneg hq3' (sub_nonneg.mpr hx)]
  have hy : (1-d)*q2*(1-q3) ≤ 1 := by nlinarith
  have b3 : (1-d)*q2*(1-q3) - s ≤ (1-d)*q2*(1-q3)*(1-s) := by
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hy)]
  linarith

/-- **The matrix test on the corner box.** For `d, s ∈ [0, 1/4000]`, `w, a ∈ [3999/4000, 1]` and
every `b ∈ [0,1]`, the matrix of (ext:matrix) at `r = 0` is nonnegative on the nonnegative
orthant: `[p(1 − P(N=0)) − M H](Σz)² − p M b E[zᵀ Bᵀ D B z] ≥ 0`, with `H = 1 − 0.501 b`,
`M = 1 + w + s − d`, `p = max(2, 1 + w + s)`. -/
theorem corner_box {d w aa s b : ℝ} (hd : 0 ≤ d ∧ d ≤ 1/4000)
    (hw : 3999/4000 ≤ w ∧ w ≤ 1) (ha : 3999/4000 ≤ aa ∧ aa ≤ 1)
    (hs : 0 ≤ s ∧ s ≤ 1/4000) (hb : 0 ≤ b ∧ b ≤ 1) {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) :
    let q2 := (w + aa*min w (2-w))/2
    let q3 := (w - aa*min w (2-w))/2
    let M := 1 + w + s - d
    let p := max 2 (1 + w + s)
    let P0 := d*(1-q2)*(1-q3)*(1-s)
    let H := 1 - (501/1000)*b
    0 ≤ (p*(1 - P0) - M*H) * (∑ j, z j)^2 - p*M*b*qf d q2 q3 s M z := by
  intro q2 q3 M p P0 H
  have hmin : min w (2-w) = w := min_eq_left (by linarith)
  have hq2 : q2 = w*(1+aa)/2 := by simp only [q2, hmin]; ring
  have hq3 : q3 = w*(1-aa)/2 := by simp only [q3, hmin]; ring
  have hε : (0:ℝ) ≤ 1/4000 ∧ (1/4000:ℝ) ≤ 1/1000 := by norm_num
  have hpm := main_prob hε hd ⟨by linarith, hw.2⟩ ⟨by linarith, ha.2⟩ hs
  rw [← hq2, ← hq3] at hpm
  have hq2b : 0 ≤ q2 ∧ q2 ≤ 1 := by rw [hq2]; constructor <;> nlinarith
  have hq3b : 0 ≤ q3 ∧ q3 ≤ 1 := by rw [hq3]; constructor <;> nlinarith
  have hq2l : 1 - 3/8000 ≤ q2 := by rw [hq2]; nlinarith
  have hMlo : 7/4 ≤ M := by simp only [M]; linarith
  have hMhi : M ≤ 21/10 := by simp only [M]; linarith
  have hqf := qf_le ⟨hd.1, by linarith⟩ hq2b hq3b ⟨hs.1, by linarith⟩ hMlo hMhi hz
  have hp1 : 1 + w + s ≤ p := le_max_right _ _
  have hp2 : p ≤ 2 + 1/4000 := max_le (by norm_num) (by linarith)
  have hp0 : 2 ≤ p := le_max_left _ _
  set T := (∑ j, z j)^2 with hT
  have hT0 : 0 ≤ T := sq_nonneg _
  -- the first part: p(1 - P0) - M ≥ 0
  have hP0 : P0 ≤ d*(3/8000) := by
    simp only [P0]
    have e1 : 0 ≤ 1 - q3 := by linarith [hq3b.2]
    have e2 : 1 - q3 ≤ 1 := by linarith [hq3b.1]
    have e3 : 0 ≤ 1 - s := by linarith [hs.2]
    have e4 : 1 - s ≤ 1 := by linarith [hs.1]
    have e5 : 0 ≤ 1 - q2 := by linarith [hq2b.2]
    have e6 : 1 - q2 ≤ 3/8000 := by linarith
    have f1 : (1-q3)*(1-s) ≤ 1 := by nlinarith
    have f2 : 0 ≤ (1-q3)*(1-s) := by positivity
    have f3 : d*(1-q2) ≤ d*(3/8000) := mul_le_mul_of_nonneg_left e6 hd.1
    have f4 : 0 ≤ d*(1-q2) := mul_nonneg hd.1 e5
    calc d*(1-q2)*(1-q3)*(1-s) = d*(1-q2)*((1-q3)*(1-s)) := by ring
      _ ≤ d*(1-q2)*1 := mul_le_mul_of_nonneg_left f1 f4
      _ ≤ d*(3/8000) := by linarith
  have hA : 0 ≤ p*(1 - P0) - M := by
    have : p*P0 ≤ (2 + 1/4000)*(d*(3/8000)) := by
      have hP0n : 0 ≤ P0 := by
        simp only [P0]
        have := mul_nonneg (mul_nonneg (mul_nonneg hd.1 (by linarith [hq2b.2] : 0 ≤ 1 - q2))
          (by linarith [hq3b.2] : 0 ≤ 1 - q3)) (by linarith [hs.2] : 0 ≤ 1 - s)
        exact this
      nlinarith
    simp only [M] at *
    nlinarith
  -- the matrix part: p·qf ≤ 0.501 (Σz)²
  have hlam : p * qf d q2 q3 s M z ≤ (501/1000) * T := by
    have h1 : qf d q2 q3 s M z ≤ (1/4)*(1 + 4*(1/4000))*T := by
      refine hqf.trans ?_
      have : 1 - pr d q2 q3 s main ≤ 4*(1/4000) := by linarith
      nlinarith
    have hqf0 : 0 ≤ qf d q2 q3 s M z := by
      unfold qf
      refine sum_nonneg fun o _ => mul_nonneg (pr_nonneg ⟨hd.1, by linarith⟩ hq2b hq3b
        ⟨hs.1, by linarith⟩ o) ?_
      unfold form
      refine sum_nonneg fun j _ => sum_nonneg fun k _ => ?_
      exact mul_nonneg (mul_nonneg (u_nonneg hz j) (V_bounds (by linarith) _ j k).1)
        (u_nonneg hz k)
    calc p * qf d q2 q3 s M z ≤ (2 + 1/4000) * ((1/4)*(1 + 4*(1/4000))*T) :=
          mul_le_mul hp2 h1 hqf0 (by norm_num)
      _ ≤ (501/1000) * T := by nlinarith
  have hM0 : 0 ≤ M := by linarith
  simp only [H]
  nlinarith [mul_nonneg hb.1 hM0, mul_le_mul_of_nonneg_left hlam (mul_nonneg hM0 hb.1),
    mul_nonneg hA hT0]

end Reservations.Exterior.MatrixCorner
