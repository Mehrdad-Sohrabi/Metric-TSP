import Reservations.BernRegion
import Reservations.MatrixLaw

/-!
# The remaining count may be taken shifted binomial (Draft lines 1351–1356)

"At fixed `v` and fixed ordering only the count law of `Y` matters. As in Lemma ext:bern it
suffices to take `Y = k + Bin(m, s/m)`, `v = k + s`, `0 ≤ s ≤ m`."

* `expect_eq_count`, `expect_threeValued`: the expectation of a function of a Bernoulli count,
  and its value at a vector with entries in `{0, x, 1}` (a shifted binomial).
* `expect_nonneg_of_binomial`: by Hoeffding's extremal theorem
  (`TSPGap.Bernoulli.exists_min_three_valued`), a functional `E g(Y)` of an independent Bernoulli
  count is nonnegative as soon as it is nonnegative for every shifted binomial of the same mean.
* `avg_nonneg_of_binomial`: the same for a count with `IndependentSum p Y`.
* `test`, `test_lin`, `matrix_binomial`: the draft's matrix test at one `z` (the `MatrixLaw`
  model, `P(N = 0) = d(1-q₂)(1-q₃)P(Y = 0)`) is affine in the law of `Y`; hence for an
  independent Bernoulli `Y` it follows from the test at every shifted binomial law of the same
  mean (`binLaw k m x`, the law of `min(k + Bin(m, x), 5)`).
* `test_mono`: monotonicity in `p` ("sufficient by ... monotonicity of `H_i/p`"): if `M H ≥ 0`
  the test at `p₀ > 0` implies the test at every `p ≥ p₀`.
-/

noncomputable section
namespace Reservations.Exterior.BinomialLaw
open Finset TSPGap TSPGap.Bernoulli
open Reservations.Exterior.Trials (generating trials IndependentSum coefficient gen_mean trials_mean)

/-- `E g(k + Bin(m, x))`. -/
def binExp (g : ℕ → ℝ) (k m : ℕ) (x : ℝ) : ℝ :=
  ∑ y ∈ range (m+1), g (k+y) * ((m.choose y : ℝ) * x^y * (1-x)^(m-y))

theorem binExp_add (g g' : ℕ → ℝ) (k m : ℕ) (x : ℝ) :
    binExp (fun n => g n + g' n) k m x = binExp g k m x + binExp g' k m x := by
  unfold binExp; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem binExp_one (k m : ℕ) (x : ℝ) : binExp (fun _ => 1) k m x = 1 := by
  unfold binExp
  have h := (add_pow x (1-x) m).symm
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun _ _ => by beta_reduce; ring

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `E g(Y) = ∑ₙ g(n) P(Y = n)`. -/
theorem expect_eq_count (g : ℕ → ℝ) (q : ι → ℝ) :
    expect g q = ∑ n ∈ range (Fintype.card ι + 1), g n * probCount q n := by
  rw [expect_def, ← sum_fiberwise_of_maps_to (s := univ) (t := range (Fintype.card ι + 1))
    (g := fun t : Finset ι => t.card)
    (fun t _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ t)))]
  refine sum_congr rfl fun n _ => ?_
  rw [probCount_def, mul_sum]
  have hset : ({t ∈ (univ : Finset (Finset ι)) | t.card = n}) = univ.powersetCard n := by
    ext t; simp [mem_powersetCard]
  rw [hset]
  exact sum_congr rfl fun t ht => by rw [(mem_powersetCard.mp ht).2]

theorem probCount_big (q : ι → ℝ) {n : ℕ} (hn : Fintype.card ι < n) : probCount q n = 0 := by
  rw [probCount_def, powersetCard_eq_empty.mpr (by simpa using hn), sum_empty]

/-- At a vector with entries in `{0, x, 1}` the count is a shifted binomial. -/
theorem expect_threeValued (g : ℕ → ℝ) (q : ι → ℝ) (O Z : Finset ι) (x : ℝ)
    (hO : ∀ i ∈ O, q i = 1) (hZ : ∀ i ∈ Z, q i = 0)
    (hx : ∀ i, i ∉ O → i ∉ Z → q i = x) (hOZ : Disjoint O Z) :
    expect g q = binExp g O.card (univ \ (O ∪ Z)).card x := by
  set k := O.card with hk
  set m := (univ \ (O ∪ Z)).card with hm
  have hkm : k + m ≤ Fintype.card ι := by
    have hd : Disjoint O (univ \ (O ∪ Z)) :=
      Disjoint.mono_left subset_union_left disjoint_sdiff
    have := card_le_univ (O ∪ (univ \ (O ∪ Z)))
    rwa [card_union_of_disjoint hd] at this
  have hval : ∀ y, probCount q (k + y) =
      (m.choose y : ℝ) * (x ^ y * (1 - x) ^ (m - y)) := by
    intro y
    rw [probCount_threeValued q O Z x hO hZ hx hOZ (k + y) (Nat.le_add_right _ _)]
    simp only [hk, hm, Nat.add_sub_cancel_left]
  rw [expect_eq_count]
  rw [← sum_subset (s₁ := range (k + (m + 1))) (s₂ := range (Fintype.card ι + 1))
    (fun n hn => mem_range.mpr (by have := mem_range.mp hn; omega))]
  · rw [sum_range_add]
    have h0 : ∑ n ∈ range k, g n * probCount q n = 0 :=
      sum_eq_zero fun n hn => by
        rw [probCount_eq_zero_of_lt q O hO (mem_range.mp hn), mul_zero]
    rw [h0, zero_add]
    unfold binExp
    exact sum_congr rfl fun y _ => by rw [hval]; ring
  · intro n _ hn
    have hn' : k + m < n := by have := mem_range.not.mp hn; omega
    obtain ⟨y, rfl⟩ : ∃ y, n = k + y := ⟨n - k, by omega⟩
    rw [hval, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, mul_zero]

/-- Hoeffding's reduction: nonnegativity at every shifted binomial of the same mean suffices. -/
theorem expect_nonneg_of_binomial (g : ℕ → ℝ) (q : ι → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (H : ∀ (k m : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → (k:ℝ) + m * x = ∑ i, q i →
      0 ≤ binExp g k m x) :
    0 ≤ expect g q := by
  have h0 : 0 ≤ ∑ i, q i := sum_nonneg fun i _ => (hq i).1
  have h1 : ∑ i, q i ≤ (Fintype.card ι : ℝ) := by
    simpa using sum_le_sum (s := (univ : Finset ι)) (fun i _ => (hq i).2)
  obtain ⟨q', _, hsum, ⟨x, hx0, hx1, ht⟩, hmin⟩ := exists_min_three_valued g (∑ i, q i) h0 h1
  refine le_trans ?_ (hmin q hq rfl)
  let O := univ.filter fun i => q' i = 1
  let Z := univ.filter fun i => q' i = 0
  have hO : ∀ i ∈ O, q' i = 1 := fun _ h => (mem_filter.mp h).2
  have hZ : ∀ i ∈ Z, q' i = 0 := fun _ h => (mem_filter.mp h).2
  have hv : ∀ i, i ∉ O → i ∉ Z → q' i = x := by
    intro i ho hz
    have h1' : q' i ≠ 1 := fun h => ho (mem_filter.mpr ⟨mem_univ _, h⟩)
    have h0' : q' i ≠ 0 := fun h => hz (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact ((ht i).resolve_left h0').resolve_right h1'
  have hd : Disjoint O Z := disjoint_left.mpr fun i hi hj =>
    one_ne_zero ((hO i hi).symm.trans (hZ i hj))
  rw [expect_threeValued g q' O Z x hO hZ hv hd]
  exact H _ _ x hx0.le hx1.le ((sum_threeValued q' O Z x hO hZ hv hd).symm.trans hsum)

end

section
variable {Ω : Type} [Fintype Ω]

theorem avg_count (p : Law Ω) (Y : Ω → ℕ) (g : ℕ → ℝ) (B : ℕ) (hB : ∀ t, Y t < B) :
    p.avg (fun t => g (Y t)) =
      ∑ n ∈ range B, g n * p.avg (fun t => if Y t = n then (1:ℝ) else 0) := by
  have e : ∀ t, g (Y t) = ∑ n ∈ range B, g n * (if Y t = n then (1:ℝ) else 0) := by
    intro t
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]; simp [hB t]
  calc p.avg (fun t => g (Y t))
      = p.avg (fun t => ∑ n ∈ range B, g n * (if Y t = n then (1:ℝ) else 0)) := by
        simp only [← e]
    _ = ∑ n ∈ range B, p.avg (fun t => g n * (if Y t = n then (1:ℝ) else 0)) :=
        p.avg_sum _ _
    _ = _ := sum_congr rfl fun n _ => p.avg_smul _ _

/-- For an independent Bernoulli count, `E g(Y)` is the Bernoulli expectation. -/
theorem avg_eq_expect {p : Law Ω} {Y : Ω → ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (he : generating p Y = trials a) (g : ℕ → ℝ) :
    p.avg (fun t => g (Y t)) = expect g a := by
  set B := Fintype.card ι + 1 + ∑ t, Y t with hB
  have hY : ∀ t, Y t < B := fun t => by
    have := single_le_sum (s := univ) (fun t _ => Nat.zero_le (Y t)) (mem_univ t); omega
  have hc : ∀ n, p.avg (fun t => if Y t = n then (1:ℝ) else 0) = probCount a n := by
    intro n
    rw [← coefficient, he, trials, probCount_eq_coeff]
  rw [avg_count p Y g B hY, expect_eq_count]
  simp only [hc]
  refine (sum_subset (fun n hn => mem_range.mpr (by have := mem_range.mp hn; omega)) ?_).symm
  intro n _ hn
  rw [probCount_big a (by have := mem_range.not.mp hn; omega), mul_zero]

/-- Lemma ext:bern, general form: a functional of an independent Bernoulli count is
nonnegative if it is nonnegative at every shifted binomial `k + Bin(m, x)` of the same mean. -/
theorem avg_nonneg_of_binomial {p : Law Ω} {Y : Ω → ℕ} (h : IndependentSum p Y) (g : ℕ → ℝ)
    (H : ∀ (k m : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → (k:ℝ) + m * x = p.avg (fun t => (Y t : ℝ)) →
      0 ≤ binExp g k m x) :
    0 ≤ p.avg (fun t => g (Y t)) := by
  classical
  obtain ⟨ι, fi, a, ha, he⟩ := h
  have hs : (∑ i, a i) = p.avg (fun t => (Y t : ℝ)) := by
    rw [← trials_mean, ← he, gen_mean]
  rw [avg_eq_expect a he g]
  exact expect_nonneg_of_binomial g a ha fun k m x h0 h1 hk => H k m x h0 h1 (hk.trans hs)

end

/-! ### The matrix test is affine in the law of the remaining count -/

open MatrixLaw (pr qf form)

/-- The point mass at `y`. -/
def pt (y : Fin 6) : Fin 6 → ℝ := fun y' => if y' = y then 1 else 0

/-- The value `5` stands for `Y ≥ 5`. -/
def cap (n : ℕ) : Fin 6 := ⟨min n 5, by omega⟩

/-- The law of `min(Y, 5)`. -/
def lawOf {Ω : Type} [Fintype Ω] (p : Law Ω) (Y : Ω → ℕ) : Fin 6 → ℝ :=
  fun y => p.avg (fun t => if cap (Y t) = y then 1 else 0)

/-- The law of `min(k + Bin(m, x), 5)`. -/
def binLaw (k m : ℕ) (x : ℝ) : Fin 6 → ℝ :=
  fun y => binExp (fun n => if cap n = y then 1 else 0) k m x

/-- The draft's matrix test at one `z`:
`[p(1 − d(1−q₂)(1−q₃)P(Y=0)) − M H]·(∑ z)² − p M·zᵀE[BᵀRB]z`. -/
def test (P H d q2 q3 : ℝ) (py : Fin 6 → ℝ) (b r R c M a : ℝ) (z : Fin 8 → ℝ) : ℝ :=
  (P * (1 - d * (1 - q2) * (1 - q3) * py 0) - M * H) * (∑ j, z j)^2
    - P * M * qf d q2 q3 py b r R c M a z

theorem pr_lin (d q2 q3 : ℝ) (py : Fin 6 → ℝ) (o : MatrixLaw.Out) :
    pr d q2 q3 py o = ∑ y, py y * pr d q2 q3 (pt y) o := by
  rw [sum_eq_single o.2.2.2]
  · simp only [MatrixLaw.pr, pt, ite_true, mul_one]; ring
  · intro y _ hy
    simp only [MatrixLaw.pr, pt, Ne.symm hy, ite_false]; ring
  · intro h; exact absurd (mem_univ _) h

theorem qf_lin (d q2 q3 : ℝ) (py : Fin 6 → ℝ) (b r R c M a : ℝ) (z : Fin 8 → ℝ) :
    qf d q2 q3 py b r R c M a z = ∑ y, py y * qf d q2 q3 (pt y) b r R c M a z := by
  calc qf d q2 q3 py b r R c M a z
      = ∑ o, (∑ y, py y * pr d q2 q3 (pt y) o) * form b r R c M a o z := by
        unfold MatrixLaw.qf; exact sum_congr rfl fun o _ => by rw [← pr_lin]
    _ = _ := by
        unfold MatrixLaw.qf
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun o _ => by ring

theorem test_lin (P H d q2 q3 : ℝ) (py : Fin 6 → ℝ) (b r R c M a : ℝ) (z : Fin 8 → ℝ)
    (hpy : ∑ y, py y = 1) :
    test P H d q2 q3 py b r R c M a z =
      ∑ y, py y * test P H d q2 q3 (pt y) b r R c M a z := by
  have h0 : ∑ y, py y * pt y 0 = py 0 := by
    rw [sum_eq_single 0]
    · simp [pt]
    · intro y _ hy; simp [pt, Ne.symm hy]
    · intro h; exact absurd (mem_univ _) h
  set T := ∑ j, z j
  set Q := fun y => qf d q2 q3 (pt y) b r R c M a z
  calc test P H d q2 q3 py b r R c M a z
      = (P - M*H) * T^2 * (∑ y, py y) - P*d*(1-q2)*(1-q3)*T^2 * (∑ y, py y * pt y 0)
          - P*M * (∑ y, py y * Q y) := by
        unfold test; rw [qf_lin, hpy, h0]; ring
    _ = ∑ y, ((P - M*H) * T^2 * py y - P*d*(1-q2)*(1-q3)*T^2 * (py y * pt y 0)
          - P*M * (py y * Q y)) := by
        rw [sum_sub_distrib, sum_sub_distrib, mul_sum, mul_sum, mul_sum]
    _ = _ := sum_congr rfl fun y _ => by unfold test; ring

theorem lawOf_sum {Ω : Type} [Fintype Ω] (p : Law Ω) (Y : Ω → ℕ) : ∑ y, lawOf p Y y = 1 := by
  unfold lawOf
  rw [← p.avg_sum]
  have : ∀ t, (∑ y : Fin 6, if cap (Y t) = y then (1:ℝ) else 0) = 1 := fun t => by
    rw [sum_ite_eq]; simp
  simp only [this, p.avg_const]

theorem binLaw_sum (k m : ℕ) (x : ℝ) : ∑ y, binLaw k m x y = 1 := by
  unfold binLaw
  calc ∑ y, binExp (fun n => if cap n = y then (1:ℝ) else 0) k m x
      = binExp (fun _ => (1:ℝ)) k m x := by
        unfold binExp
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_mul, sum_ite_eq]; simp
    _ = 1 := binExp_one k m x

theorem sum_law {Ω : Type} [Fintype Ω] (G : Fin 6 → ℝ) (p : Law Ω) (Y : Ω → ℕ) :
    ∑ y, lawOf p Y y * G y = p.avg (fun t => G (cap (Y t))) := by
  calc ∑ y, lawOf p Y y * G y
      = ∑ y, p.avg (fun t => G y * (if cap (Y t) = y then (1:ℝ) else 0)) :=
        sum_congr rfl fun y _ => by rw [p.avg_smul]; unfold lawOf; ring
    _ = p.avg (fun t => ∑ y, G y * (if cap (Y t) = y then (1:ℝ) else 0)) := (p.avg_sum _ _).symm
    _ = _ := by
        refine congrArg p.avg (funext fun t => ?_)
        simp only [mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq]; simp

theorem sum_bin (G : Fin 6 → ℝ) (k m : ℕ) (x : ℝ) :
    ∑ y, binLaw k m x y * G y = binExp (fun n => G (cap n)) k m x := by
  unfold binLaw binExp
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq]; simp only [mem_univ, ite_true]; ring

/-- The matrix test for an independent Bernoulli remaining count follows from the test at
every shifted binomial law of the same mean (`v = k + m x`, `0 ≤ x ≤ 1`, including `x = 0`). -/
theorem matrix_binomial {Ω : Type} [Fintype Ω] {p : Law Ω} {Y : Ω → ℕ}
    (h : IndependentSum p Y) (P H d q2 q3 b r R c M a : ℝ) (z : Fin 8 → ℝ)
    (hb : ∀ (k m : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → (k:ℝ) + m * x = p.avg (fun t => (Y t : ℝ)) →
      0 ≤ test P H d q2 q3 (binLaw k m x) b r R c M a z) :
    0 ≤ test P H d q2 q3 (lawOf p Y) b r R c M a z := by
  have hl : test P H d q2 q3 (lawOf p Y) b r R c M a z =
      p.avg (fun t => test P H d q2 q3 (pt (cap (Y t))) b r R c M a z) :=
    (test_lin _ _ _ _ _ _ _ _ _ _ _ _ _ (lawOf_sum p Y)).trans
      (sum_law (fun y => test P H d q2 q3 (pt y) b r R c M a z) p Y)
  have hbin : ∀ k m x, test P H d q2 q3 (binLaw k m x) b r R c M a z =
      binExp (fun n => test P H d q2 q3 (pt (cap n)) b r R c M a z) k m x := fun k m x =>
    (test_lin _ _ _ _ _ _ _ _ _ _ _ _ _ (binLaw_sum k m x)).trans
      (sum_bin (fun y => test P H d q2 q3 (pt y) b r R c M a z) k m x)
  rw [hl]
  exact avg_nonneg_of_binomial h (fun n => test P H d q2 q3 (pt (cap n)) b r R c M a z)
    fun k m x h0 h1 hk => (hb k m x h0 h1 hk).trans_eq (hbin k m x)

/-- Monotonicity in `p`: with `M H ≥ 0`, the test at `p₀ > 0` implies it at every `p ≥ p₀`. -/
theorem test_mono {P0 P H d q2 q3 b r R c M a : ℝ} {py : Fin 6 → ℝ} {z : Fin 8 → ℝ}
    (hP0 : 0 < P0) (hP : P0 ≤ P) (hMH : 0 ≤ M * H)
    (h : 0 ≤ test P0 H d q2 q3 py b r R c M a z) :
    0 ≤ test P H d q2 q3 py b r R c M a z := by
  unfold test at h ⊢
  set X := (1 - d * (1 - q2) * (1 - q3) * py 0) * (∑ j, z j)^2 - M * qf d q2 q3 py b r R c M a z
  have hT : 0 ≤ M * H * (∑ j, z j)^2 := mul_nonneg hMH (sq_nonneg _)
  have h0 : 0 ≤ P0 * X - M * H * (∑ j, z j)^2 := by
    have : P0 * X - M * H * (∑ j, z j)^2 =
        (P0 * (1 - d * (1 - q2) * (1 - q3) * py 0) - M * H) * (∑ j, z j)^2
          - P0 * M * qf d q2 q3 py b r R c M a z := by simp only [X]; ring
    rw [this]; exact h
  have hX : 0 ≤ X := by
    rcases le_or_gt 0 X with hX | hX
    · exact hX
    · nlinarith
  have : (P * (1 - d * (1 - q2) * (1 - q3) * py 0) - M * H) * (∑ j, z j)^2
      - P * M * qf d q2 q3 py b r R c M a z = P * X - M * H * (∑ j, z j)^2 := by
    simp only [X]; ring
  rw [this]; nlinarith

end Reservations.Exterior.BinomialLaw
