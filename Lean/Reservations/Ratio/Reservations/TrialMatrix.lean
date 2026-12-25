import Reservations.PrefixCoupling
import Reservations.ChildMatrix

/-!
# The per-child matrix input from independent trials (Draft lines 1296–1361)

For one child, let the designated exits be a sum of independent trials `Z_j` (`j : K`) with
means `q_j` and weights `h_j` (`Σ h = 1`), as given by the derivative formulas. Distinguish the
trial `t₁` (largest mean) and `t₂, t₃` (largest weights among the others); the remaining trials
`rest` form the count `Y`.

* `trialLaw`: the law of the success set; `Single.block b h L D = E[hᵀ R h]` for the draft's
  `L, D` (`ChildMatrix.block_eq_avg`).
* `E_split`: integrating out `t₁, t₂, t₃`; `prefLaw`: for an order `l` of `rest`, the law of
  `(Y, Z₁, Z₂, Z₃)` with the successes of `rest` the prefix of `l` of length `Y`;
  `block_decomp`: by the prefix coupling, `E[hᵀRh] = Σᵢ wᵢ E_{prefLaw (ord i)}[hᵀRh]`.
* `pref_le_qf`: each term is at most `zᵢᵀ E[BᵀRB] zᵢ` for explicit `zᵢ ≥ 0`, `Σ zᵢ = 1`
  (`EightCoord.avg_le_qf`).
* `child_matrix`: hence the per-child matrix input of `Single.endpoint_hit` follows from the
  eight-coordinate test (`BinomialLaw.test ≥ 0` on the simplex) for the law `py` of `min(Y,5)`.
-/

noncomputable section
namespace Reservations.Exterior.TrialMatrix
open Finset

variable {K : Type} [Fintype K] [DecidableEq K]

/-- `P(Z = b)` for a trial of mean `θ`. -/
def bp (θ : ℝ) : Bool → ℝ
  | true => θ
  | false => 1 - θ

/-- Add `t` if the trial succeeded. -/
def addIf : Bool → K → Finset K → Finset K
  | true, t, U => insert t U
  | false, _, U => U

/-- The remaining trials. -/
def rest (t1 t2 t3 : K) : Finset K := univ \ {t1, t2, t3}

theorem bp_nonneg {θ : ℝ} (h : 0 ≤ θ ∧ θ ≤ 1) (b : Bool) : 0 ≤ bp θ b := by
  cases b
  · show 0 ≤ 1 - θ; linarith [h.2]
  · exact h.1

theorem bp_sum (θ : ℝ) : ∑ b : Bool, bp θ b = 1 := by
  rw [Fintype.sum_bool]; simp only [bp]; ring

section
variable {q : K → ℝ}

theorem E_add (T : Finset K) (f g : Finset K → ℝ) :
    Prefix.E q T (fun U => f U + g U) = Prefix.E q T f + Prefix.E q T g := by
  unfold Prefix.E; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem E_smul (T : Finset K) (c : ℝ) (f : Finset K → ℝ) :
    Prefix.E q T (fun U => c * f U) = c * Prefix.E q T f := by
  unfold Prefix.E; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem E_insert_bool {a : K} {T : Finset K} (ha : a ∉ T) (F : Finset K → ℝ) :
    Prefix.E q (insert a T) F =
      bp (q a) true * Prefix.E q T (fun U => F (addIf true a U)) +
        bp (q a) false * Prefix.E q T (fun U => F (addIf false a U)) := by
  rw [Prefix.E_insert ha]
  simp only [bp, addIf]
  ring

/-- The expectation over trials `t₁, t₂, t₃`, given the successes `U` of the others. -/
def inner (q : K → ℝ) (t1 t2 t3 : K) (F : Finset K → ℝ) (U : Finset K) : ℝ :=
  ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, bp (q t1) b1 * bp (q t2) b2 * bp (q t3) b3 *
    F (addIf b1 t1 (addIf b2 t2 (addIf b3 t3 U)))

theorem univ_split {t1 t2 t3 : K} :
    (univ : Finset K) = insert t1 (insert t2 (insert t3 (rest t1 t2 t3))) := by
  ext x
  simp only [rest, mem_univ, mem_insert, mem_sdiff, mem_singleton, true_and, true_iff]
  tauto

theorem E_split {t1 t2 t3 : K} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (F : Finset K → ℝ) :
    Prefix.E q univ F = Prefix.E q (rest t1 t2 t3) (inner q t1 t2 t3 F) := by
  have n3 : t3 ∉ rest t1 t2 t3 := by simp [rest]
  have n2 : t2 ∉ insert t3 (rest t1 t2 t3) := by simp [rest, h23]
  have n1 : t1 ∉ insert t2 (insert t3 (rest t1 t2 t3)) := by simp [rest, h12, h13]
  rw [univ_split, E_insert_bool n1, E_insert_bool n2, E_insert_bool n2, E_insert_bool n3,
    E_insert_bool n3, E_insert_bool n3, E_insert_bool n3]
  unfold inner
  simp only [Fintype.sum_bool, E_add, E_smul]
  ring

end

/-! ### The prefix law -/

/-- The value `5` stands for `Y ≥ 5`. -/
def cap6 {m : ℕ} (y : Fin (m + 1)) : Fin 6 := ⟨min y.val 5, by omega⟩

/-- For an order `l` of `rest` (length `m`): the law of `(Y, Z₁, Z₂, Z₃)`. -/
def prefLaw (q : K → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (t1 t2 t3 : K) (m : ℕ)
    (hm : (rest t1 t2 t3).card = m) : Law (Fin (m + 1) × Bool × Bool × Bool) where
  mass ω := Prefix.cnt q (rest t1 t2 t3) ω.1 * (bp (q t1) ω.2.1 * bp (q t2) ω.2.2.1 *
    bp (q t3) ω.2.2.2)
  nonneg ω := mul_nonneg (Prefix.cnt_nonneg hq _ _)
    (mul_nonneg (mul_nonneg (bp_nonneg (hq _) _) (bp_nonneg (hq _) _)) (bp_nonneg (hq _) _))
  normalized := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul, bp_sum, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun y => Prefix.cnt q (rest t1 t2 t3) y), ← hm]
    have := Prefix.E_eq_layers (q := q) (rest t1 t2 t3) (fun _ => 1)
    rw [Prefix.E_one] at this
    exact this.symm

/-- The success set at an outcome of the prefix law for the order `l`. -/
def succSet (l : List K) (t1 t2 t3 : K) {m : ℕ} (ω : Fin (m + 1) × Bool × Bool × Bool) :
    Finset K :=
  addIf ω.2.1 t1 (addIf ω.2.2.1 t2 (addIf ω.2.2.2 t3 (l.take ω.1).toFinset))

theorem pref_avg {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (t1 t2 t3 : K) {m : ℕ}
    (hm : (rest t1 t2 t3).card = m) (l : List K) (F : Finset K → ℝ) :
    (prefLaw q hq t1 t2 t3 m hm).avg (fun ω => F (succSet l t1 t2 t3 ω)) =
      ∑ y ∈ range (m + 1), Prefix.cnt q (rest t1 t2 t3) y *
        inner q t1 t2 t3 F (l.take y).toFinset := by
  unfold Law.avg prefLaw succSet inner
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun y => ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
    Prefix.cnt q (rest t1 t2 t3) y * (bp (q t1) b1 * bp (q t2) b2 * bp (q t3) b3) *
      F (addIf b1 t1 (addIf b2 t2 (addIf b3 t3 (l.take y).toFinset))))]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun b1 _ => sum_congr rfl fun b2 _ => sum_congr rfl fun b3 _ => ?_
  ring

/-- The law of the success set of all trials. -/
def trialLaw (q : K → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : Law (Finset K) where
  mass U := Prefix.wgt q univ U
  nonneg U := Prefix.wgt_nonneg hq univ U
  normalized := by
    have := Prefix.E_one (q := q) (univ : Finset K)
    unfold Prefix.E at this
    rw [powerset_univ] at this
    simpa using this

theorem trial_avg {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (F : Finset K → ℝ) :
    (trialLaw q hq).avg F = Prefix.E q univ F := by
  unfold Law.avg trialLaw Prefix.E
  rw [powerset_univ]

/-- The prefix coupling of the remaining trials, with `t₁, t₂, t₃` integrated out. -/
theorem decomp {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {t1 t2 t3 : K} (h12 : t1 ≠ t2)
    (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (ord : ι → List K),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, (ord i).length = (rest t1 t2 t3).card ∧ (ord i).toFinset = rest t1 t2 t3) ∧
      ∀ F, (trialLaw q hq).avg F = ∑ i, w i *
        (prefLaw q hq t1 t2 t3 _ rfl).avg (fun ω => F (succSet (ord i) t1 t2 t3 ω)) := by
  obtain ⟨ι, hι, w, ord, hw0, hw1, hord, hE⟩ := Prefix.coupling_E hq (rest t1 t2 t3)
  refine ⟨ι, hι, w, ord, hw0, hw1, hord, fun F => ?_⟩
  rw [trial_avg, E_split h12 h13 h23, hE]
  exact sum_congr rfl fun i _ => by rw [pref_avg]

/-! ### Coordinates of the prefix model -/

section coords
variable (l : List K) (t1 t2 t3 : K)

/-- The coordinate of a trial: `t₁, t₂, t₃ ↦ 0, 1, 2`; the entry of `l` at position `k < 4`
`↦ 3 + k`; the others are pooled in `7`. -/
def phi (j : K) : Fin 8 :=
  if j = t1 then 0 else if j = t2 then 1 else if j = t3 then 2
  else if h : l.idxOf j < 4 then ⟨3 + l.idxOf j, by omega⟩ else 7

/-- The pooled weights. -/
def fib (h : K → ℝ) (a : Fin 8) : ℝ := ∑ j ∈ univ.filter (fun j => phi l t1 t2 t3 j = a), h j

/-- The weight vector `z` with `Bz` the pooled weights. -/
def zvec (h : K → ℝ) : Fin 8 → ℝ :=
  ![fib l t1 t2 t3 h 0, fib l t1 t2 t3 h 1 - fib l t1 t2 t3 h 3,
    fib l t1 t2 t3 h 2 - fib l t1 t2 t3 h 3, 3 * fib l t1 t2 t3 h 3, fib l t1 t2 t3 h 4,
    fib l t1 t2 t3 h 5, fib l t1 t2 t3 h 6, fib l t1 t2 t3 h 7]

theorem u_zvec (h : K → ℝ) (a : Fin 8) :
    MatrixCorner.u (zvec l t1 t2 t3 h) a = fib l t1 t2 t3 h a := by
  fin_cases a <;> simp [MatrixCorner.u, zvec] <;> ring

end coords

/-- The eight-coordinate outcome. -/
def outc {m : ℕ} (ω : Fin (m + 1) × Bool × Bool × Bool) : MatrixLaw.Out :=
  (ω.2.1, ω.2.2.1, ω.2.2.2, cap6 ω.1)

/-- The law of `min(Y, 5)`. -/
def pyOf (q : K → ℝ) (t1 t2 t3 : K) (y' : Fin 6) : ℝ :=
  ∑ y : Fin ((rest t1 t2 t3).card + 1), if cap6 y = y' then Prefix.cnt q (rest t1 t2 t3) y else 0

theorem mem_addIf {b : Bool} {t j : K} {U : Finset K} :
    j ∈ addIf b t U ↔ (b = true ∧ j = t) ∨ j ∈ U := by
  cases b <;> simp [addIf]

theorem card_addIf {b : Bool} {t : K} {U : Finset K} (ht : t ∉ U) :
    (addIf b t U).card = MatrixCorner.ind b + U.card := by
  cases b
  · simp [addIf, MatrixCorner.ind]
  · simp only [addIf, MatrixCorner.ind, card_insert_of_notMem ht, if_true]; omega

section facts
variable {l : List K} {t1 t2 t3 : K} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
  (hnd : l.Nodup) (hset : l.toFinset = rest t1 t2 t3)
include hset

theorem mem_pre {j : K} {y : ℕ} : j ∈ (l.take y).toFinset ↔ j ∈ rest t1 t2 t3 ∧ l.idxOf j < y := by
  rw [List.mem_toFinset, ← hset, List.mem_toFinset]
  constructor
  · intro hj
    have hl : j ∈ l := List.mem_of_mem_take hj
    exact ⟨hl, (List.mem_take_iff_idxOf_lt hl).mp hj⟩
  · rintro ⟨hl, hlt⟩
    exact (List.mem_take_iff_idxOf_lt hl).mpr hlt

theorem t_not_pre {y : ℕ} {t : K} (ht : t ∉ rest t1 t2 t3) : t ∉ (l.take y).toFinset :=
  fun h => ht ((mem_pre hset).mp h).1

omit hset in
theorem t1_not_rest : t1 ∉ rest t1 t2 t3 := by simp [rest]
omit hset in
theorem t2_not_rest : t2 ∉ rest t1 t2 t3 := by simp [rest]
omit hset in
theorem t3_not_rest : t3 ∉ rest t1 t2 t3 := by simp [rest]

include h12 h13 h23 in
theorem mem_succSet {m : ℕ} (ω : Fin (m + 1) × Bool × Bool × Bool) (j : K) :
    j ∈ succSet l t1 t2 t3 ω ↔ (ω.2.1 = true ∧ j = t1) ∨ (ω.2.2.1 = true ∧ j = t2) ∨
      (ω.2.2.2 = true ∧ j = t3) ∨ (j ∈ rest t1 t2 t3 ∧ l.idxOf j < ω.1) := by
  unfold succSet
  rw [mem_addIf, mem_addIf, mem_addIf, mem_pre hset]

include h12 h13 h23 hnd in
theorem card_succSet {m : ℕ} (hm : l.length = m) (ω : Fin (m + 1) × Bool × Bool × Bool) :
    (succSet l t1 t2 t3 ω).card = MatrixCorner.ind ω.2.1 + MatrixCorner.ind ω.2.2.1 +
      MatrixCorner.ind ω.2.2.2 + ω.1 := by
  have n3 : t3 ∉ (l.take ω.1).toFinset := t_not_pre hset t3_not_rest
  have n2 : t2 ∉ addIf ω.2.2.2 t3 (l.take ω.1).toFinset := by
    rw [mem_addIf]; rintro (⟨_, h⟩ | h)
    · exact h23 h
    · exact t_not_pre hset t2_not_rest h
  have n1 : t1 ∉ addIf ω.2.2.1 t2 (addIf ω.2.2.2 t3 (l.take ω.1).toFinset) := by
    rw [mem_addIf, mem_addIf]; rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
    · exact h12 h
    · exact h13 h
    · exact t_not_pre hset t1_not_rest h
  have hpre : ((l.take ω.1).toFinset).card = ω.1 := by
    rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take, hm]
    omega
  unfold succSet
  rw [card_addIf n1, card_addIf n2, card_addIf n3, hpre]
  ring

end facts

/-! ### The eight-coordinate model at each order -/

theorem succ_zero (o : MatrixLaw.Out) : MatrixLaw.succ o 0 = MatrixCorner.ind o.1 := by
  unfold MatrixLaw.succ; simp

theorem succ_one (o : MatrixLaw.Out) : MatrixLaw.succ o 1 = MatrixCorner.ind o.2.1 := by
  unfold MatrixLaw.succ; simp

theorem succ_two (o : MatrixLaw.Out) : MatrixLaw.succ o 2 = MatrixCorner.ind o.2.2.1 := by
  unfold MatrixLaw.succ; simp

theorem succ_seven (o : MatrixLaw.Out) : MatrixLaw.succ o 7 = 0 := by
  unfold MatrixLaw.succ; simp

theorem succ_low (o : MatrixLaw.Out) {p : ℕ} (hp : p < 4) :
    MatrixLaw.succ o ⟨3 + p, by omega⟩ = if 3 + p ≤ (o.2.2.2 : ℕ) + 2 then 1 else 0 := by
  unfold MatrixLaw.succ
  have h0 : (⟨3 + p, by omega⟩ : Fin 8) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have h1 : (⟨3 + p, by omega⟩ : Fin 8) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this <;> omega
  have h2 : (⟨3 + p, by omega⟩ : Fin 8) ≠ 2 := by
    intro h; have := congrArg Fin.val h; simp at this <;> omega
  have h7 : (⟨3 + p, by omega⟩ : Fin 8) ≠ 7 := by
    intro h; have := congrArg Fin.val h; simp at this <;> omega
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h7]

section model
variable {l : List K} {t1 t2 t3 : K} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
  (hnd : l.Nodup) (hset : l.toFinset = rest t1 t2 t3)

theorem not_rest {j : K} (hj : j ∉ rest t1 t2 t3) : j = t1 ∨ j = t2 ∨ j = t3 := by
  simp only [rest, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_not] at hj
  exact hj

theorem phi_t1 : phi l t1 t2 t3 t1 = 0 := by simp [phi]

include h12 in
theorem phi_t2 : phi l t1 t2 t3 t2 = 1 := by simp [phi, Ne.symm h12]

include h13 h23 in
theorem phi_t3 : phi l t1 t2 t3 t3 = 2 := by simp [phi, Ne.symm h13, Ne.symm h23]

theorem phi_rest {j : K} (hj : j ∈ rest t1 t2 t3) :
    phi l t1 t2 t3 j = if h : l.idxOf j < 4 then ⟨3 + l.idxOf j, by omega⟩ else 7 := by
  have hj' : j ≠ t1 ∧ j ≠ t2 ∧ j ≠ t3 := by
    simp only [rest, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hj
    tauto
  unfold phi
  rw [if_neg hj'.1, if_neg hj'.2.1, if_neg hj'.2.2]

theorem phi_rest_ge3 {j : K} (hj : j ∈ rest t1 t2 t3) : 3 ≤ (phi l t1 t2 t3 j : ℕ) := by
  rw [phi_rest hj]; split_ifs <;> simp

include h12 h13 h23 hset in
theorem phi_inj : ∀ j k, phi l t1 t2 t3 j = phi l t1 t2 t3 k → phi l t1 t2 t3 j ≠ 7 → j = k := by
  intro j k hjk h7
  have small : ∀ x, x ∉ rest t1 t2 t3 → (phi l t1 t2 t3 x : ℕ) ≤ 2 := by
    intro x hx
    rcases not_rest hx with rfl | rfl | rfl
    · rw [phi_t1]; simp
    · rw [phi_t2 h12]; simp
    · rw [phi_t3 h13 h23]; simp
  have hv := congrArg Fin.val hjk
  rcases em (j ∈ rest t1 t2 t3) with hj | hj <;> rcases em (k ∈ rest t1 t2 t3) with hk | hk
  · rw [phi_rest hj, phi_rest hk] at hjk
    rw [phi_rest hj] at h7
    have hjl : j ∈ l := by rw [← List.mem_toFinset, hset]; exact hj
    split_ifs at hjk h7 with p1 p2 p2
    · have := congrArg Fin.val hjk
      simp only [Fin.val_mk] at this
      exact (List.idxOf_inj hjl).mp (by omega)
    · have := congrArg Fin.val hjk; simp at this; omega
    · exact absurd rfl h7
    · exact absurd rfl h7
  · have := phi_rest_ge3 (l := l) hj; have := small k hk; omega
  · have := phi_rest_ge3 (l := l) hk; have := small j hj; omega
  · rcases not_rest hj with rfl | rfl | rfl <;> rcases not_rest hk with rfl | rfl | rfl
    all_goals first
      | rfl
      | (simp only [phi_t1, phi_t2 h12, phi_t3 h13 h23] at hv; simp at hv)

include h12 h13 h23 hnd hset in
theorem zeta_eq {m : ℕ} (hm : l.length = m) (ω : Fin (m + 1) × Bool × Bool × Bool)
    (h4 : (succSet l t1 t2 t3 ω).card ≤ 4) (j : K) :
    EightCoord.zeta (succSet l t1 t2 t3 ω) j = MatrixLaw.succ (outc ω) (phi l t1 t2 t3 j) := by
  have hc := card_succSet h12 h13 h23 hnd hset hm ω
  have hy : (ω.1 : ℕ) ≤ 4 := by rw [hc] at h4; omega
  have hmem := mem_succSet h12 h13 h23 hset ω j
  unfold EightCoord.zeta
  rcases em (j ∈ rest t1 t2 t3) with hj | hj
  · have hj' : j ≠ t1 ∧ j ≠ t2 ∧ j ≠ t3 := by
      simp only [rest, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hj
      tauto
    have hiff : j ∈ succSet l t1 t2 t3 ω ↔ l.idxOf j < ω.1 := by
      rw [hmem]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
        · exact absurd h hj'.1
        · exact absurd h hj'.2.1
        · exact absurd h hj'.2.2
        · exact h
      · intro h; exact Or.inr (Or.inr (Or.inr ⟨hj, h⟩))
    rw [phi_rest hj]
    split_ifs with h1 h2 h2
    · have := hiff.mp h1
      rw [succ_low _ h2]
      rw [if_pos (show 3 + l.idxOf j ≤ ((outc ω).2.2.2 : ℕ) + 2 from
        (show 3 + l.idxOf j ≤ min (ω.1 : ℕ) 5 + 2 by omega))]
    · have := hiff.mp h1
      exact absurd this (by omega)
    · have : ¬ (l.idxOf j < ω.1) := fun h => h1 (hiff.mpr h)
      rw [succ_low _ h2]
      rw [if_neg (show ¬ (3 + l.idxOf j ≤ ((outc ω).2.2.2 : ℕ) + 2) from
        (show ¬ (3 + l.idxOf j ≤ min (ω.1 : ℕ) 5 + 2) by omega))]
    · rw [succ_seven]
  · rcases not_rest hj with rfl | rfl | rfl
    · rw [phi_t1, succ_zero]
      have : j ∈ succSet l j t2 t3 ω ↔ ω.2.1 = true := by
        rw [hmem]; constructor
        · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩)
          · exact h
          · exact absurd h h12
          · exact absurd h h13
          · exact absurd h hj
        · intro h; exact Or.inl ⟨h, rfl⟩
      simp only [this, outc, MatrixCorner.ind]
      exact if_congr Iff.rfl rfl rfl
    · rw [phi_t2 h12, succ_one]
      have : j ∈ succSet l t1 j t3 ω ↔ ω.2.2.1 = true := by
        rw [hmem]; constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
          · exact absurd h.symm h12
          · exact h
          · exact absurd h h23
          · exact absurd h hj
        · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
      simp only [this, outc, MatrixCorner.ind]
      exact if_congr Iff.rfl rfl rfl
    · rw [phi_t3 h13 h23, succ_two]
      have : j ∈ succSet l t1 t2 j ω ↔ ω.2.2.2 = true := by
        rw [hmem]; constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact absurd h.symm h13
          · exact absurd h.symm h23
          · exact h
          · exact absurd h hj
        · intro h; exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
      simp only [this, outc, MatrixCorner.ind]
      exact if_congr Iff.rfl rfl rfl

theorem cnt_outc {m : ℕ} (ω : Fin (m + 1) × Bool × Bool × Bool) :
    MatrixLaw.cnt (outc ω) = MatrixCorner.ind ω.2.1 + MatrixCorner.ind ω.2.2.1 +
      MatrixCorner.ind ω.2.2.2 + min (ω.1 : ℕ) 5 := rfl

end model

/-! ### The law of the eight-coordinate outcome -/

theorem hlaw {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (t1 t2 t3 : K) (o' : MatrixLaw.Out) :
    (prefLaw q hq t1 t2 t3 _ rfl).avg (fun ω => if outc ω = o' then (1:ℝ) else 0) =
      MatrixLaw.pr (1 - q t1) (q t2) (q t3) (pyOf q t1 t2 t3) o' := by
  obtain ⟨c1, c2, c3, c4⟩ := o'
  unfold Law.avg prefLaw outc MatrixLaw.pr pyOf
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_bool]
  cases c1 <;> cases c2 <;> cases c3 <;> by_cases hy : cap6 y = c4 <;> simp [hy, bp] <;> ring

/-! ### The pooled weights -/

section weights
variable {l : List K} {t1 t2 t3 : K} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
  (hset : l.toFinset = rest t1 t2 t3) {h : K → ℝ} (hh : ∀ j, 0 ≤ h j)
include hh

theorem fib_nonneg (a : Fin 8) : 0 ≤ fib l t1 t2 t3 h a := sum_nonneg fun j _ => hh j

include h12 in
theorem fib_one_ge : h t2 ≤ fib l t1 t2 t3 h 1 :=
  single_le_sum (fun j _ => hh j) (mem_filter.mpr ⟨mem_univ _, phi_t2 h12⟩)

include h13 h23 in
theorem fib_two_ge : h t3 ≤ fib l t1 t2 t3 h 2 :=
  single_le_sum (fun j _ => hh j) (mem_filter.mpr ⟨mem_univ _, phi_t3 h13 h23⟩)

include h12 h13 h23 hset in
theorem fib_three_le (hmax : ∀ j ∈ rest t1 t2 t3, h j ≤ h t2 ∧ h j ≤ h t3) :
    fib l t1 t2 t3 h 3 ≤ h t2 ∧ fib l t1 t2 t3 h 3 ≤ h t3 := by
  set F3 := univ.filter (fun j => phi l t1 t2 t3 j = 3) with hF3
  have hsub : ∀ j ∈ F3, j ∈ rest t1 t2 t3 := by
    intro j hj
    have hp : phi l t1 t2 t3 j = 3 := (mem_filter.mp hj).2
    by_contra hr
    rcases not_rest hr with rfl | rfl | rfl
    · rw [phi_t1] at hp; exact absurd hp (by decide)
    · rw [phi_t2 h12] at hp; exact absurd hp (by decide)
    · rw [phi_t3 h13 h23] at hp; exact absurd hp (by decide)
  have hone : ∀ j ∈ F3, ∀ k ∈ F3, j = k := by
    intro j hj k hk
    have hpj : phi l t1 t2 t3 j = 3 := (mem_filter.mp hj).2
    have hpk : phi l t1 t2 t3 k = 3 := (mem_filter.mp hk).2
    exact phi_inj h12 h13 h23 hset j k (hpj.trans hpk.symm) (by rw [hpj]; decide)
  have hfib : fib l t1 t2 t3 h 3 = ∑ j ∈ F3, h j := rfl
  rcases F3.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [hfib, he, sum_empty]; exact ⟨hh t2, hh t3⟩
  · have hx1 : F3 = {x} := eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => hone y hy x hx⟩
    rw [hfib, hx1, sum_singleton]
    exact hmax x (hsub x hx)

omit hh in
theorem fib_sum : ∑ a, fib l t1 t2 t3 h a = ∑ j, h j :=
  sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := phi l t1 t2 t3)
    (fun _ _ => mem_univ _) h

include h12 h13 h23 hset in
theorem zvec_nonneg (hmax : ∀ j ∈ rest t1 t2 t3, h j ≤ h t2 ∧ h j ≤ h t3) (a : Fin 8) :
    0 ≤ zvec l t1 t2 t3 h a := by
  have f0 := fib_nonneg (l := l) (t1 := t1) (t2 := t2) (t3 := t3) hh
  have f1 := fib_one_ge (l := l) (t3 := t3) h12 hh
  have f2 := fib_two_ge (l := l) (t2 := t2) h13 h23 hh
  have f3 := fib_three_le h12 h13 h23 hset hh hmax
  fin_cases a <;> simp [zvec] <;> linarith [f0 0, f0 3, f0 4, f0 5, f0 6, f0 7]

omit hh in
theorem zvec_sum (hs : ∑ j, h j = 1) : ∑ a, zvec l t1 t2 t3 h a = 1 := by
  rw [← MatrixCorner.u_sum]
  simp only [u_zvec]
  rw [fib_sum, hs]

end weights

/-! ### One order of the prefix coupling, and the child -/

theorem nodup_of {l : List K} {T : Finset K} (hl : l.length = T.card) (hs : l.toFinset = T) :
    l.Nodup := by
  have : l.dedup = l := (List.dedup_sublist l).eq_of_length
    (by rw [← List.card_toFinset, hs, hl])
  exact this ▸ List.nodup_dedup l

theorem pref_le_qf {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {t1 t2 t3 : K} (h12 : t1 ≠ t2)
    (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) {l : List K} (hl : l.length = (rest t1 t2 t3).card)
    (hset : l.toFinset = rest t1 t2 t3) {h : K → ℝ} (hh : ∀ j, 0 ≤ h j) (hs : ∑ j, h j = 1)
    {b r R c M a : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r ∧ r ≤ 1)
    (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4) (ha : 0 ≤ a) :
    (prefLaw q hq t1 t2 t3 _ rfl).avg (fun ω => ∑ j, ∑ k,
        h j * EightCoord.Rtr b r R c M a (succSet l t1 t2 t3 ω) j k * h k) ≤
      MatrixLaw.qf (1 - q t1) (q t2) (q t3) (pyOf q t1 t2 t3) b r R c M a (zvec l t1 t2 t3 h) := by
  have hnd := nodup_of hl hset
  refine EightCoord.avg_le_qf _ hb hr hR hc ha h hh hs (succSet l t1 t2 t3) outc
    (phi l t1 t2 t3) (zvec l t1 t2 t3 h) (fun i => u_zvec l t1 t2 t3 h i)
    (phi_inj h12 h13 h23 hset) ?_ ?_ (hlaw hq t1 t2 t3)
  · intro ω h4
    refine ⟨?_, zeta_eq h12 h13 h23 hnd hset hl ω h4⟩
    have hc' := card_succSet h12 h13 h23 hnd hset hl ω
    rw [cnt_outc, hc']
    rw [hc'] at h4
    omega
  · intro ω h5
    have hc' := card_succSet h12 h13 h23 hnd hset hl ω
    rw [cnt_outc]
    rw [hc'] at h5
    omega

/-- **The per-child matrix input** of `Single.endpoint_hit`, for the draft's `L, D` over
independent trials, from the eight-coordinate test on the simplex for the law `py` of
`min(Y, 5)`. The trial `t₁` is arbitrary here; `t₂, t₃` must carry the largest weights among the
remaining trials. -/
theorem child_matrix {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {t1 t2 t3 : K} (h12 : t1 ≠ t2)
    (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) {h : K → ℝ} (hh : ∀ j, 0 ≤ h j) (hs : ∑ j, h j = 1)
    (hmax : ∀ j ∈ rest t1 t2 t3, h j ≤ h t2 ∧ h j ≤ h t3)
    {P H b r R c M a : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r ∧ r ≤ 1)
    (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4) (ha : 0 ≤ a) (hPM : 0 ≤ P * M)
    (htest : ∀ z : Fin 8 → ℝ, (∀ j, 0 ≤ z j) → ∑ j, z j = 1 →
      0 ≤ BinomialLaw.test P H (1 - q t1) (q t2) (q t3) (pyOf q t1 t2 t3) b r R c M a z) :
    0 ≤ P * (1 - (1 - q t1) * (1 - q t2) * (1 - q t3) * pyOf q t1 t2 t3 0) - M * H -
      P * M * Single.block b h (ChildMatrix.Lfun (trialLaw q hq) id r)
        (ChildMatrix.Dfun (trialLaw q hq) id r R c M a) := by
  obtain ⟨ι, hι, w, ord, hw0, hw1, hord, hdec⟩ := decomp hq h12 h13 h23
  refine ChildMatrix.matrix_input univ w (fun i _ => hw0 i) hw1
    (fun i => (prefLaw q hq t1 t2 t3 _ rfl).avg (fun ω => ∑ j, ∑ k,
      h j * EightCoord.Rtr b r R c M a (succSet (ord i) t1 t2 t3 ω) j k * h k))
    (fun i => zvec (ord i) t1 t2 t3 h) (b := b) (r := r) (R := R) (c := c) (a := a) hPM ?_ ?_ ?_ ?_
  · rw [ChildMatrix.block_eq_avg, hdec]
    rfl
  · intro i _
    exact pref_le_qf hq h12 h13 h23 (hord i).1 (hord i).2 hh hs hb hr hR hc ha
  · intro i _
    exact zvec_sum hs
  · intro i _
    exact htest _ (zvec_nonneg h12 h13 h23 (hord i).2 hh hmax) (zvec_sum hs)

end Reservations.Exterior.TrialMatrix
