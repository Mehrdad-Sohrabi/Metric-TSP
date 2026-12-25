import Reservations.TwoChainPairing

/-!
# The advance vector of rule (iii) on actual columns

Place the volume of every pair of `TwoChainPairing` on a column `col i k`, for
instance an auxiliary arc from the designated child of the head direction `i`
to that of the tail direction `k`. The resulting vector `advance` is
nonnegative, and for any nonnegative row functional `f` (a row of the
incidence matrix):

* `cover_left`: if `f` is one on every column from a prefix of `t` directions
  to the remaining ones, the advance vector gives the row at least the deficit
  `δ` of `left_cover`; `cover_right` is the suffix version;
* `advance_cost`: if a pair's column costs at most `base + ex i + ex k`, the
  advance vector costs at most `base·(L + R) + ∑ ex i · m i`.

`rule_iii` packages both for a family of rows, each a prefix or a suffix.
-/
noncomputable section
namespace Reservations.TwoChain.Data
open Finset

variable (P : Data) {C : Type} [Fintype C] [DecidableEq C] (col : ℕ → ℕ → C)

/-- The advance vector: the volume of every pair, placed on its column. -/
def advance (j : C) : ℝ :=
  ∑ i ∈ range P.N, ∑ k ∈ range P.N, if col i k = j then P.pair i k else 0

omit [Fintype C] in
theorem advance_nonneg : 0 ≤ P.advance col := fun j =>
  sum_nonneg fun i _ => sum_nonneg fun k _ => by
    split_ifs
    · exact P.pair_nonneg i k
    · exact le_rfl

/-- A linear functional on columns, evaluated at the advance vector. -/
theorem dot_advance (f : C → ℝ) :
    ∑ j, f j * P.advance col j =
      ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k * f (col i k) := by
  unfold advance
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [mul_ite,mul_zero]
  rw [sum_ite_eq univ (col i k) (fun j => f j * P.pair i k),ite_eq_left (mem_univ _),mul_comm]

theorem cover_left (f : C → ℝ) (hf : ∀ j, 0 ≤ f j) {t : ℕ} (ht : t ≤ P.N)
    (hit : ∀ i < t, ∀ k, t ≤ k → k < P.N → f (col i k) = 1)
    {δ : ℝ} (h1 : δ ≤ P.pos t) (h2 : δ ≤ P.L) (h3 : δ + P.R ≤ P.M - P.pos t) :
    δ ≤ ∑ j, f j * P.advance col j := by
  rw [dot_advance]
  refine (P.left_cover ht h1 h2 h3).trans ?_
  have sub : ∑ i ∈ range t, ∑ k ∈ Ico t P.N, P.pair i k =
      ∑ i ∈ range t, ∑ k ∈ Ico t P.N, P.pair i k * f (col i k) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
    rw [hit i (mem_range.mp hi) k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2,mul_one]
  rw [sub]
  have nn : ∀ i k, 0 ≤ P.pair i k * f (col i k) := fun i k =>
    mul_nonneg (P.pair_nonneg i k) (hf _)
  calc ∑ i ∈ range t, ∑ k ∈ Ico t P.N, P.pair i k * f (col i k)
      ≤ ∑ i ∈ range t, ∑ k ∈ range P.N, P.pair i k * f (col i k) :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
          (fun k hk => mem_range.mpr (mem_Ico.mp hk).2) fun k _ _ => nn i k
    _ ≤ ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k * f (col i k) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr ht)
          fun i _ _ => sum_nonneg fun k _ => nn i k

theorem cover_right (f : C → ℝ) (hf : ∀ j, 0 ≤ f j) {t : ℕ} (ht : t ≤ P.N)
    (hit : ∀ i, t ≤ i → i < P.N → ∀ k < t, f (col i k) = 1)
    {δ : ℝ} (h1 : δ ≤ P.M - P.pos t) (h2 : δ ≤ P.R) (h3 : δ + P.L ≤ P.pos t) :
    δ ≤ ∑ j, f j * P.advance col j := by
  rw [dot_advance]
  refine (P.right_cover ht h1 h2 h3).trans ?_
  have sub : ∑ i ∈ Ico t P.N, ∑ k ∈ range t, P.pair i k =
      ∑ i ∈ Ico t P.N, ∑ k ∈ range t, P.pair i k * f (col i k) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
    rw [hit i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 k (mem_range.mp hk),mul_one]
  rw [sub]
  have nn : ∀ i k, 0 ≤ P.pair i k * f (col i k) := fun i k =>
    mul_nonneg (P.pair_nonneg i k) (hf _)
  calc ∑ i ∈ Ico t P.N, ∑ k ∈ range t, P.pair i k * f (col i k)
      ≤ ∑ i ∈ Ico t P.N, ∑ k ∈ range P.N, P.pair i k * f (col i k) :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr ht)
          fun k _ _ => nn i k
    _ ≤ ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k * f (col i k) :=
        sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
          fun i _ _ => sum_nonneg fun k _ => nn i k

theorem advance_cost (cost : C → ℝ) (base : ℝ) (ex : ℕ → ℝ) (hb : 0 ≤ base)
    (hex : ∀ i, 0 ≤ ex i)
    (hw : ∀ i < P.N, ∀ k < P.N, i ≠ k → cost (col i k) ≤ base + ex i + ex k) :
    ∑ j, cost j * P.advance col j ≤ base * (P.L + P.R) + ∑ i ∈ range P.N, ex i * P.m i := by
  rw [dot_advance]
  exact P.cost_le (fun i k => cost (col i k)) base ex hb hex hw

end Data

/-- Rule (iii) in advance: rows `ρ` are prefix tests (`left r = true`, the left chain) or
suffix tests (the right chain) with threshold `thr r` and deficit `δ r`, read through the
nonnegative functionals `f r`. If each deficit meets the conditions of `left_cover` or
`right_cover`, and each column joining the two sides of a test enters it, one vector
covers every deficit at a cost of at most `base·(L + R) + ∑ ex i · m i`. -/
theorem rule_iii (P : Data) {C ρ : Type} [Fintype C] [DecidableEq C] (col : ℕ → ℕ → C)
    (rows : Finset ρ) (left : ρ → Bool) (thr : ρ → ℕ) (δ : ρ → ℝ) (f : ρ → C → ℝ)
    (hf : ∀ r j, 0 ≤ f r j) (hthr : ∀ r ∈ rows, thr r ≤ P.N)
    (lenter : ∀ r ∈ rows, left r = true →
      ∀ i < thr r, ∀ k, thr r ≤ k → k < P.N → f r (col i k) = 1)
    (renter : ∀ r ∈ rows, left r = false →
      ∀ i, thr r ≤ i → i < P.N → ∀ k < thr r, f r (col i k) = 1)
    (lcond : ∀ r ∈ rows, left r = true →
      δ r ≤ P.pos (thr r) ∧ δ r ≤ P.L ∧ δ r + P.R ≤ P.M - P.pos (thr r))
    (rcond : ∀ r ∈ rows, left r = false →
      δ r ≤ P.M - P.pos (thr r) ∧ δ r ≤ P.R ∧ δ r + P.L ≤ P.pos (thr r))
    (cost : C → ℝ) (base : ℝ) (ex : ℕ → ℝ) (hb : 0 ≤ base) (hex : ∀ i, 0 ≤ ex i)
    (hw : ∀ i < P.N, ∀ k < P.N, i ≠ k → cost (col i k) ≤ base + ex i + ex k) :
    ∃ v : C → ℝ, 0 ≤ v ∧ (∀ r ∈ rows, δ r ≤ ∑ j, f r j * v j) ∧
      ∑ j, cost j * v j ≤ base * (P.L + P.R) + ∑ i ∈ Finset.range P.N, ex i * P.m i := by
  refine ⟨P.advance col,P.advance_nonneg col,fun r hr => ?_,
    P.advance_cost col cost base ex hb hex hw⟩
  cases hl : left r
  · obtain ⟨h1,h2,h3⟩ := rcond r hr hl
    exact P.cover_right col (f r) (hf r) (hthr r hr) (renter r hr hl) h1 h2 h3
  · obtain ⟨h1,h2,h3⟩ := lcond r hr hl
    exact P.cover_left col (f r) (hf r) (hthr r hr) (lenter r hr hl) h1 h2 h3

end Reservations.TwoChain
