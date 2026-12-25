import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The prefix coupling (Draft lines 1237–1245)

"Couple the successful indices to a prefix of a random ordering independent of the total.
... If the last odds are `a` and earlier elementary symmetric functions are `e_j`, last-index
inclusion has probability `a e_{s-1}/(e_s + a e_{s-1})`, increasing in `s` by log-concavity. Use one
uniform variable for all sizes and fill from an independent nested ordering on earlier indices by
induction."

For independent trials on a finite set `T` (success probabilities `q`), with success set `S`:
* `E q T F = E F(S)`, `layer q T y F = E[F(S); |S| = y]`, `cnt q T y = P(|S| = y)`.
* `coupling`: there is a finite law `w` on orders `ord i` of `T` (lists of length `|T|` with
  underlying set `T`) such that for every layer `y` and every `F`,
  `E[F(S); |S| = y] = P(|S| = y) · ∑ᵢ wᵢ F(first y entries of ord i)`.
  So the order is independent of the count, and the successes are its prefix.
* `coupling_E`: `E F(S) = ∑ᵢ wᵢ ∑_y P(|S| = y) F(prefix_y(ord i))`.

The order is built by inserting one trial at a time, at a position `j` with `P(j < s) = Θ s`;
`Θ` is monotone by the PF2 inequalities `c i · c (j+1) ≤ c (i+1) · c j` (`i ≤ j`) of the count law
(`cnt_pf2`, proved here by Bernoulli convolution as in `TSPGap.LogConcave`), and zero-mass layers
impose no constraint.
-/

noncomputable section
namespace Reservations.Exterior.Prefix
open Finset

variable {K : Type*} [DecidableEq K]

/-- The probability weight of the success set `U ⊆ T`. -/
def wgt (q : K → ℝ) (T U : Finset K) : ℝ := (∏ i ∈ U, q i) * ∏ i ∈ T \ U, (1 - q i)

/-- `E F(S)` for the success set `S` of independent trials on `T`. -/
def E (q : K → ℝ) (T : Finset K) (F : Finset K → ℝ) : ℝ := ∑ U ∈ T.powerset, wgt q T U * F U

/-- `E[F(S); |S| = y]`. -/
def layer (q : K → ℝ) (T : Finset K) (y : ℕ) (F : Finset K → ℝ) : ℝ :=
  E q T (fun U => if U.card = y then F U else 0)

/-- `P(|S| = y)`. -/
def cnt (q : K → ℝ) (T : Finset K) (y : ℕ) : ℝ := layer q T y (fun _ => 1)

/-- Insert `a` at position `i`. -/
def ins (l : List K) (i : ℕ) (a : K) : List K := l.take i ++ a :: l.drop i

/-- The running maximum. -/
def runMax (G : ℕ → ℝ) : ℕ → ℝ
  | 0 => G 0
  | k + 1 => max (runMax G k) (G (k + 1))

/-- The running maximum, shifted by one, starting at `0`. -/
def shiftMax (G : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => runMax G k

section basic
variable {q : K → ℝ}

theorem E_congr {T : Finset K} {f g : Finset K → ℝ} (h : ∀ U ∈ T.powerset, f U = g U) :
    E q T f = E q T g := sum_congr rfl fun U hU => by rw [h U hU]

theorem E_empty (F : Finset K → ℝ) : E q ∅ F = F ∅ := by
  simp [E, wgt]

theorem E_insert {a : K} {T : Finset K} (ha : a ∉ T) (F : Finset K → ℝ) :
    E q (insert a T) F = (1 - q a) * E q T F + q a * E q T (fun U => F (insert a U)) := by
  unfold E
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun U hU => ?_
    have hU' : a ∉ U := fun h => ha (mem_powerset.mp hU h)
    unfold wgt
    rw [insert_sdiff_of_notMem _ hU', prod_insert (fun h => ha (mem_sdiff.mp h).1)]
    ring
  · refine sum_congr rfl fun U hU => ?_
    have hU' : a ∉ U := fun h => ha (mem_powerset.mp hU h)
    unfold wgt
    rw [prod_insert hU', insert_sdiff_insert, sdiff_insert_of_notMem ha]
    ring

theorem E_one (T : Finset K) : E q T (fun _ => 1) = 1 := by
  induction T using Finset.induction_on with
  | empty => rw [E_empty]
  | insert a T ha ih => rw [E_insert ha, ih]; ring

theorem layer_empty (y : ℕ) (F : Finset K → ℝ) :
    layer q ∅ y F = if y = 0 then F ∅ else 0 := by
  unfold layer
  rw [E_empty]
  by_cases h : y = 0
  · subst h; simp
  · simp [h, Ne.symm h]

theorem cnt_empty (y : ℕ) : cnt q (∅ : Finset K) y = if y = 0 then 1 else 0 :=
  layer_empty y _

theorem layer_insert_zero {a : K} {T : Finset K} (ha : a ∉ T) (F : Finset K → ℝ) :
    layer q (insert a T) 0 F = (1 - q a) * layer q T 0 F := by
  unfold layer
  rw [E_insert ha]
  have h0 : E q T (fun U => if (insert a U).card = 0 then F (insert a U) else 0) = 0 := by
    unfold E
    beta_reduce
    refine sum_eq_zero fun U _ => ?_
    rw [if_neg (by rw [card_eq_zero]; exact insert_ne_empty a U), mul_zero]
  rw [h0, mul_zero, add_zero]

theorem layer_insert_succ {a : K} {T : Finset K} (ha : a ∉ T) (y : ℕ) (F : Finset K → ℝ) :
    layer q (insert a T) (y + 1) F =
      (1 - q a) * layer q T (y + 1) F + q a * layer q T y (fun U => F (insert a U)) := by
  unfold layer
  rw [E_insert ha]
  have h2 : E q T (fun U => if (insert a U).card = y + 1 then F (insert a U) else 0) =
      E q T (fun U => if U.card = y then F (insert a U) else 0) := E_congr fun U hU => by
    have hU' : a ∉ U := fun h => ha (mem_powerset.mp hU h)
    simp only [card_insert_of_notMem hU', Nat.add_right_cancel_iff]
  rw [h2]

theorem cnt_insert_zero {a : K} {T : Finset K} (ha : a ∉ T) :
    cnt q (insert a T) 0 = (1 - q a) * cnt q T 0 :=
  layer_insert_zero ha _

theorem cnt_insert_succ {a : K} {T : Finset K} (ha : a ∉ T) (y : ℕ) :
    cnt q (insert a T) (y + 1) = (1 - q a) * cnt q T (y + 1) + q a * cnt q T y :=
  layer_insert_succ ha y _

theorem wgt_nonneg (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T U : Finset K) : 0 ≤ wgt q T U :=
  mul_nonneg (prod_nonneg fun i _ => (hq i).1) (prod_nonneg fun i _ => sub_nonneg.mpr (hq i).2)

theorem cnt_nonneg (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T : Finset K) (y : ℕ) : 0 ≤ cnt q T y := by
  unfold cnt layer E
  beta_reduce
  refine sum_nonneg fun U _ => mul_nonneg (wgt_nonneg hq T U) ?_
  split_ifs <;> norm_num

theorem layer_big {T : Finset K} {y : ℕ} (hy : T.card < y) (F : Finset K → ℝ) :
    layer q T y F = 0 := by
  unfold layer E
  beta_reduce
  refine sum_eq_zero fun U hU => ?_
  have : U.card ≤ T.card := card_le_card (mem_powerset.mp hU)
  rw [if_neg (by omega), mul_zero]

theorem E_eq_layers (T : Finset K) (F : Finset K → ℝ) :
    E q T F = ∑ y ∈ range (T.card + 1), layer q T y F := by
  unfold layer E
  beta_reduce
  rw [sum_comm]
  refine sum_congr rfl fun U hU => ?_
  rw [← mul_sum, sum_ite_eq,
    if_pos (mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hU))))]

/-- The order-two Pólya-frequency inequalities of the count law. -/
theorem cnt_pf2 (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T : Finset K) :
    ∀ i j, i ≤ j → cnt q T i * cnt q T (j + 1) ≤ cnt q T (i + 1) * cnt q T j := by
  induction T using Finset.induction_on with
  | empty =>
    intro i j _
    simp [cnt_empty]
  | insert a T ha ih =>
    intro i j hij
    have hα : 0 ≤ 1 - q a := sub_nonneg.mpr (hq a).2
    have hβ : 0 ≤ q a := (hq a).1
    have hc0 : ∀ k, 0 ≤ cnt q T k := fun k => cnt_nonneg hq T k
    rcases i with _ | i'
    · rcases j with _ | j'
      · exact le_of_eq (mul_comm _ _)
      · rw [cnt_insert_zero ha, cnt_insert_succ ha (j' + 1), cnt_insert_succ ha 0,
          cnt_insert_succ ha j']
        have e1 := mul_le_mul_of_nonneg_left (ih 0 (j' + 1) (Nat.zero_le _)) (mul_nonneg hα hα)
        nlinarith [mul_nonneg (mul_nonneg hα hβ) (mul_nonneg (hc0 (0 + 1)) (hc0 j')),
          mul_nonneg (mul_nonneg hβ hβ) (mul_nonneg (hc0 0) (hc0 j'))]
    · rcases j with _ | j'
      · omega
      · have hij' : i' ≤ j' := by omega
        rw [cnt_insert_succ ha i', cnt_insert_succ ha (j' + 1), cnt_insert_succ ha (i' + 1),
          cnt_insert_succ ha j']
        have h1 := ih (i' + 1) (j' + 1) (by omega)
        have h2 := ih i' j' hij'
        have h3 : cnt q T i' * cnt q T (j' + 1 + 1) ≤ cnt q T (i' + 1 + 1) * cnt q T j' := by
          rcases hij'.eq_or_lt with h | h
          · subst h; exact le_of_eq (mul_comm _ _)
          · have := ih i' (j' + 1) (by omega)
            have := ih (i' + 1) j' (by omega)
            linarith
        nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hα hα),
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hβ hβ),
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hα hβ)]

end basic

/-! ### The running maximum -/

theorem runMax_mono (G : ℕ → ℝ) : Monotone (runMax G) :=
  monotone_nat_of_le_succ fun k => le_max_left _ _

theorem runMax_ge (G : ℕ → ℝ) (k : ℕ) : G k ≤ runMax G k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

theorem runMax_le (G : ℕ → ℝ) {B : ℝ} (k : ℕ) (h : ∀ k' ≤ k, G k' ≤ B) : runMax G k ≤ B := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih => exact max_le (ih fun k' hk => h k' (by omega)) (h (k + 1) le_rfl)

/-! ### The insertion thresholds -/

theorem theta_exists {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {a : K} {T : Finset K}
    (ha : a ∉ T) :
    ∃ Θ : ℕ → ℝ, Θ 0 = 0 ∧ (∀ s, T.card + 1 ≤ s → Θ s = 1) ∧ Monotone Θ ∧
      ∀ y, cnt q (insert a T) (y + 1) * Θ (y + 1) = q a * cnt q T y := by
  set c := cnt q T with hc
  set c' := cnt q (insert a T) with hc'
  set n := T.card with hn
  have hpf : ∀ i j, i ≤ j → c i * c (j + 1) ≤ c (i + 1) * c j := cnt_pf2 hq T
  have hc0 : ∀ k, 0 ≤ c k := fun k => cnt_nonneg hq T k
  have hc'0 : ∀ k, 0 ≤ c' k := fun k => cnt_nonneg hq _ k
  have hθ0 := (hq a).1
  have hθ1 := (hq a).2
  have hrec : ∀ y, c' (y + 1) = (1 - q a) * c (y + 1) + q a * c y := cnt_insert_succ ha
  set G : ℕ → ℝ := fun y => if 0 < c' (y + 1) then q a * c y / c' (y + 1) else 0 with hG
  have hG0 : ∀ y, 0 ≤ G y := fun y => by
    simp only [hG]; split_ifs with h
    · exact div_nonneg (mul_nonneg hθ0 (hc0 y)) h.le
    · exact le_rfl
  have hG1 : ∀ y, G y ≤ 1 := fun y => by
    simp only [hG]; split_ifs with h
    · rw [div_le_one h, hrec y]
      nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) (hc0 (y + 1))]
    · norm_num
  have hGmono : ∀ y y', y ≤ y' → 0 < c' (y + 1) → 0 < c' (y' + 1) → G y ≤ G y' := by
    intro y y' hle h1 h2
    simp only [hG, if_pos h1, if_pos h2]
    rw [div_le_div_iff₀ h1 h2, hrec y, hrec y']
    have key := mul_le_mul_of_nonneg_left (hpf y y' hle) (mul_nonneg hθ0 (sub_nonneg.mpr hθ1))
    nlinarith [key]
  have hRM : ∀ y, 0 < c' (y + 1) → runMax G y = G y := by
    intro y hy
    refine le_antisymm (runMax_le G y fun k hk => ?_) (runMax_ge G y)
    rcases (hc'0 (k + 1)).eq_or_lt with h | h
    · have hk' : ¬ (0 < c' (k + 1)) := by rw [← h]; exact lt_irrefl 0
      have : G k = 0 := by simp only [hG, if_neg hk']
      rw [this]; exact hG0 y
    · exact hGmono k y hk h hy
  have hRM1 : ∀ y, runMax G y ≤ 1 := fun y => runMax_le G y fun k _ => hG1 k
  have hRM0 : ∀ y, 0 ≤ runMax G y := fun y => (hG0 0).trans
    ((runMax_ge G 0).trans (runMax_mono G (Nat.zero_le y)))
  have hSM1 : ∀ s, shiftMax G s ≤ 1 := fun s => by
    cases s with
    | zero => show (0:ℝ) ≤ 1; norm_num
    | succ k => exact hRM1 k
  have hSMmono : Monotone (shiftMax G) := monotone_nat_of_le_succ fun s => by
    cases s with
    | zero => exact hRM0 0
    | succ k => exact runMax_mono G (Nat.le_succ k)
  refine ⟨fun s => if n + 1 ≤ s then 1 else shiftMax G s, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [if_neg (by omega)]
    rfl
  · intro s hs
    dsimp only
    rw [if_pos (by omega)]
  · refine monotone_nat_of_le_succ fun s => ?_
    by_cases h1 : n + 1 ≤ s
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      by_cases h2 : n + 1 ≤ s + 1
      · rw [if_pos h2]; exact hSM1 s
      · rw [if_neg h2]; exact hSMmono (Nat.le_succ s)
  · intro y
    dsimp only
    rcases (hc'0 (y + 1)).eq_or_lt with h | h
    · rw [← h, zero_mul]
      have := hrec y
      rw [← h] at this
      nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) (hc0 (y + 1)), mul_nonneg hθ0 (hc0 y)]
    · by_cases hny : n + 1 ≤ y + 1
      · rw [if_pos hny, mul_one, hrec y]
        have : c (y + 1) = 0 := layer_big (by omega) _
        rw [this]; ring
      · rw [if_neg hny]
        show c' (y + 1) * runMax G y = q a * c y
        rw [hRM y h]
        simp only [hG, if_pos h]
        have hne := h.ne'
        field_simp

/-! ### Insertion into a list -/

theorem ins_length (l : List K) {i : ℕ} (hi : i ≤ l.length) (a : K) :
    (ins l i a).length = l.length + 1 := by
  unfold ins
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

theorem ins_toFinset (l : List K) (i : ℕ) (a : K) :
    (ins l i a).toFinset = insert a l.toFinset := by
  unfold ins
  rw [List.toFinset_append, List.toFinset_cons, union_insert, ← List.toFinset_append,
    List.take_append_drop]

theorem ins_take_le (l : List K) {i y : ℕ} (hy : y ≤ i) (hi : i ≤ l.length) (a : K) :
    (ins l i a).take y = l.take y := by
  unfold ins
  rw [List.take_append_of_le_length (by simp only [List.length_take]; omega), List.take_take,
    min_eq_left hy]

theorem ins_take_gt (l : List K) {i y : ℕ} (hy : i < y) (hi : i ≤ l.length) (a : K) :
    ((ins l i a).take y).toFinset = insert a (l.take (y - 1)).toFinset := by
  unfold ins
  rw [List.take_append, List.take_take, min_eq_right hy.le, List.length_take, min_eq_left hi,
    show y - i = (y - 1 - i) + 1 by omega, List.take_succ_cons, List.toFinset_append,
    List.toFinset_cons, union_insert, ← List.toFinset_append, ← List.take_add,
    show i + (y - 1 - i) = y - 1 by omega]

/-- Summing over the insertion position. -/
theorem pos_sum (σ : List K) (a : K) (Θ : ℕ → ℝ) (h0 : Θ 0 = 0)
    (h1 : ∀ s, σ.length + 1 ≤ s → Θ s = 1) (y : ℕ) (F : Finset K → ℝ) :
    ∑ j ∈ range (σ.length + 1), (Θ (j + 1) - Θ j) * F ((ins σ j a).take y).toFinset =
      (1 - Θ y) * F (σ.take y).toFinset + Θ y * F (insert a (σ.take (y - 1)).toFinset) := by
  set n := σ.length with hn
  set m := min y (n + 1) with hm
  have hmn : m ≤ n + 1 := min_le_right _ _
  rw [← sum_range_add_sum_Ico _ hmn]
  have htot := sum_range_add_sum_Ico (fun j => Θ (j + 1) - Θ j) hmn
  rw [sum_range_sub, sum_range_sub] at htot
  have hlow : ∑ j ∈ range m, (Θ (j + 1) - Θ j) * F ((ins σ j a).take y).toFinset =
      Θ m * F (insert a (σ.take (y - 1)).toFinset) := by
    rw [sum_congr rfl fun j hj => by
      have := mem_range.mp hj
      rw [ins_take_gt σ (show j < y by omega) (show j ≤ σ.length by omega)],
      ← sum_mul, sum_range_sub, h0, sub_zero]
  have hhigh : ∑ j ∈ Ico m (n + 1), (Θ (j + 1) - Θ j) * F ((ins σ j a).take y).toFinset =
      (Θ (n + 1) - Θ m) * F (σ.take y).toFinset := by
    rw [sum_congr rfl fun j hj => by
      have := mem_Ico.mp hj
      rw [ins_take_le σ (show y ≤ j by omega) (show j ≤ σ.length by omega)],
      ← sum_mul]
    congr 1
    linarith
  have hΘm : Θ m = Θ y := by
    by_cases hy : y ≤ n + 1
    · rw [hm, min_eq_left hy]
    · rw [hm, min_eq_right (by omega), h1 (n + 1) le_rfl, h1 y (by omega)]
  rw [hlow, hhigh, hΘm, h1 (n + 1) le_rfl]
  ring

/-! ### The coupling -/

theorem coupling {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T : Finset K) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (ord : ι → List K),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, (ord i).length = T.card ∧ (ord i).toFinset = T) ∧
      ∀ y F, layer q T y F = cnt q T y * ∑ i, w i * F ((ord i).take y).toFinset := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => [], fun _ => zero_le_one, by simp,
      fun _ => ⟨rfl, rfl⟩, fun y F => ?_⟩
    rw [layer_empty, cnt_empty]
    split_ifs <;> simp
  | insert a T ha ih =>
    obtain ⟨ι, hι, w, ord, hw0, hw1, hord, hlay⟩ := ih
    obtain ⟨Θ, hΘ0, hΘ1, hΘm, hΘc⟩ := theta_exists hq ha
    have hwt : ∑ j : Fin (T.card + 1), (Θ (j + 1) - Θ j) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => Θ (j + 1) - Θ j), sum_range_sub, hΘ0,
        hΘ1 (T.card + 1) le_rfl, sub_zero]
    have hpos : ∀ (i : ι) (y : ℕ) (F : Finset K → ℝ), ∑ j : Fin (T.card + 1),
        (Θ (j + 1) - Θ j) * F ((ins (ord i) j a).take y).toFinset =
        (1 - Θ y) * F ((ord i).take y).toFinset +
          Θ y * F (insert a ((ord i).take (y - 1)).toFinset) := by
      intro i y F
      rw [Fin.sum_univ_eq_sum_range
        (fun j => (Θ (j + 1) - Θ j) * F ((ins (ord i) j a).take y).toFinset)]
      have hl := (hord i).1
      rw [← hl]
      exact pos_sum (ord i) a Θ hΘ0 (fun s hs => hΘ1 s (by omega)) y F
    refine ⟨ι × Fin (T.card + 1), inferInstance, fun p => w p.1 * (Θ (p.2 + 1) - Θ p.2),
      fun p => ins (ord p.1) p.2 a, ?_, ?_, ?_, ?_⟩
    · intro p
      exact mul_nonneg (hw0 _) (sub_nonneg.mpr (hΘm (Nat.le_succ _)))
    · rw [Fintype.sum_prod_type]
      simp only [← mul_sum, hwt, mul_one, hw1]
    · intro p
      have hl := (hord p.1).1
      refine ⟨?_, ?_⟩
      · rw [ins_length _ (by omega) a, hl, card_insert_of_notMem ha]
      · rw [ins_toFinset, (hord p.1).2]
    · intro y F
      rw [Fintype.sum_prod_type]
      set X := ∑ i, w i * F ((ord i).take y).toFinset with hX
      set Y := ∑ i, w i * F (insert a ((ord i).take (y - 1)).toFinset) with hY
      have hR : ∑ i, ∑ j : Fin (T.card + 1),
          w (i, j).1 * (Θ ((i, j).2 + 1) - Θ (i, j).2) *
            F ((ins (ord (i, j).1) (i, j).2 a).take y).toFinset =
          (1 - Θ y) * X + Θ y * Y := by
        rw [hX, hY, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        have := hpos i y F
        simp only [mul_assoc, ← mul_sum, this]
        ring
      rw [hR]
      cases y with
      | zero =>
        rw [layer_insert_zero ha, hlay 0 F, cnt_insert_zero ha, hΘ0]
        ring
      | succ k =>
        have hY' : Y = ∑ i, w i * F (insert a ((ord i).take k).toFinset) := by
          rw [hY, Nat.add_sub_cancel]
        rw [layer_insert_succ ha, hlay (k + 1) F, hlay k (fun U => F (insert a U)), ← hX]
        have hc := hΘc k
        have hr := cnt_insert_succ (q := q) ha k
        rw [hY']
        linear_combination (X - ∑ i, w i * F (insert a ((ord i).take k).toFinset)) * hc - X * hr

/-- The full expectation through the coupling. -/
theorem coupling_E {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T : Finset K) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (ord : ι → List K),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, (ord i).length = T.card ∧ (ord i).toFinset = T) ∧
      ∀ F, E q T F = ∑ i, w i * ∑ y ∈ range (T.card + 1),
        cnt q T y * F ((ord i).take y).toFinset := by
  obtain ⟨ι, hι, w, ord, hw0, hw1, hord, hlay⟩ := coupling hq T
  refine ⟨ι, hι, w, ord, hw0, hw1, hord, fun F => ?_⟩
  rw [E_eq_layers]
  simp only [hlay, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring

end Reservations.Exterior.Prefix
