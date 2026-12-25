import Reservations.MatrixCount

/-!
# (ext:matrix) for every law of the remaining count, at both endpoints

The eight-coordinate model of `MatrixCorner`, now with trials 1–3 of laws `d`, `q₂`, `q₃`, an
arbitrary law `py` of the remaining count (`Y ∈ {0,…,4}`, the value `5` standing for `Y ≥ 5`),
any endpoint `r ∈ [0,1]` and any table with `R ≤ 1/3`, `c ≤ 1/4`, `a ≥ 0` (the mixed and the
nonmixed tables both qualify). Entries as in the draft (Draft lines 1296–1361): with `N` the
number of successes and `Zⱼ` the success of coordinate `j`, the entry `(j,k)` is
`b·charge(2 + N − Zⱼ − Zₖ) + (ℓⱼ + ℓₖ)/2` with `ℓⱼ = r^m/m` at `m = 1 + N − Zⱼ`; the diagonal of
the seven non-pooled coordinates carries only its length charge; for `N ≥ 5` every entry is
`5b/36 + ℓ₅(r)`.

Analytic reductions (no boxes):
* `form_split`, `qf_split`: `qf = b·qC + T·∑ⱼ uⱼ·E[ℓⱼ]` with `T = ∑ z` — the length part is
  exactly linear in `u = Bz`.
* `quad_le`, `chg_form_le`, `qC_le_count`: `qC ≤ Λ·T²`, `Λ = E[λ(N)]` with
  `λ(0) = 1/2`, `λ(1) = 1/3`, `λ(2) = λ(3) = λ(4) = 1/4`, `λ(≥5) = 5/36`, for every law.
* `qC_le_entry`: `qC ≤ X·T²` as soon as every expected charge entry is at most `X`.
* `len_le_star`, `Elen_le`: `E[ℓⱼ] ≤ E[ℓ*(N)]`, `ℓ*(0) = r`, `ℓ*(N) = r^N/N`, `ℓ*(≥5) = r⁵/5`.
* `law_test`: the matrix test `A·T² − p M qf ≥ 0` from the scalar condition
  `p M (b X + Y) ≤ A`, with `X` either `Λ` or a bound on the expected charge entries, and `Y`
  either `E[ℓ*(N)]` or a bound on the `E[ℓⱼ]`. For the draft, `A = p(1 − P(N = 0)) − M H`.
-/
noncomputable section
namespace Reservations.Exterior.MatrixLaw
open Finset
open MatrixCorner (ind u u_nonneg u_sum)
set_option maxHeartbeats 4000000

/-- An outcome: trials 1, 2, 3 and the remaining count, `5` standing for `Y ≥ 5`. -/
abbrev Out := Bool × Bool × Bool × Fin 6

/-- The number of successes (at least `5` when `Y ≥ 5`). -/
def cnt (o : Out) : ℕ := ind o.1 + ind o.2.1 + ind o.2.2.1 + (o.2.2.2 : ℕ)

/-- Successes of the eight coordinates: trials 1, 2, 3, the indicators of `Y ≥ 1, …, Y ≥ 4`, and
the pooled coordinate. -/
def succ (o : Out) (j : Fin 8) : ℕ :=
  if j = 0 then ind o.1 else if j = 1 then ind o.2.1 else if j = 2 then ind o.2.2.1
  else if j = 7 then 0 else if (j : ℕ) ≤ (o.2.2.2 : ℕ) + 2 then 1 else 0

/-- Pair charges per unit `b`. -/
def chg (r R c M a : ℝ) (o : Out) (j k : Fin 8) : ℝ :=
  if 5 ≤ cnt o then 5/36
  else if j ≠ k ∨ j = 7 then Single.charge r R c M a (2 + cnt o - succ o j - succ o k) else 0

/-- Length charges. -/
def len (r : ℝ) (o : Out) (j : Fin 8) : ℝ :=
  if 5 ≤ cnt o then Single.lengthCharge r 5 else Single.lengthCharge r (1 + cnt o - succ o j)

/-- The draft's entries. -/
def ent (b r R c M a : ℝ) (o : Out) (j k : Fin 8) : ℝ :=
  b * chg r R c M a o j k + (len r o j + len r o k) / 2

/-- The probability of an outcome. -/
def pr (d q2 q3 : ℝ) (py : Fin 6 → ℝ) (o : Out) : ℝ :=
  (if o.1 then 1 - d else d) * (if o.2.1 then q2 else 1 - q2) *
    (if o.2.2.1 then q3 else 1 - q3) * py o.2.2.2

/-- The quadratic form of one outcome in `u = Bz`. -/
def form (b r R c M a : ℝ) (o : Out) (z : Fin 8 → ℝ) : ℝ :=
  ∑ j, ∑ k, u z j * ent b r R c M a o j k * u z k

/-- `zᵀ E[Bᵀ R B] z`. -/
def qf (d q2 q3 : ℝ) (py : Fin 6 → ℝ) (b r R c M a : ℝ) (z : Fin 8 → ℝ) : ℝ :=
  ∑ o, pr d q2 q3 py o * form b r R c M a o z

/-- The pair-charge part per unit `b`. -/
def qC (d q2 q3 : ℝ) (py : Fin 6 → ℝ) (r R c M a : ℝ) (z : Fin 8 → ℝ) : ℝ :=
  ∑ o, pr d q2 q3 py o * ∑ j, ∑ k, u z j * chg r R c M a o j k * u z k

/-- The expected length charge of a coordinate. -/
def Elen (d q2 q3 : ℝ) (py : Fin 6 → ℝ) (r : ℝ) (j : Fin 8) : ℝ :=
  ∑ o, pr d q2 q3 py o * len r o j

/-- The expected charge entries. -/
def Echg (d q2 q3 : ℝ) (py : Fin 6 → ℝ) (r R c M a : ℝ) (j k : Fin 8) : ℝ :=
  ∑ o, pr d q2 q3 py o * chg r R c M a o j k

/-- The count bound of one outcome. -/
def lam (n : ℕ) : ℝ := if n = 0 then 1/2 else if n = 1 then 1/3 else if n ≤ 4 then 1/4 else 5/36

/-- The largest length charge of one outcome. -/
def lenStar (r : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then r else if n ≤ 4 then Single.lengthCharge r n else Single.lengthCharge r 5

/-- `Λ = E[λ(N)]`. -/
def countLaw (d q2 q3 : ℝ) (py : Fin 6 → ℝ) : ℝ := ∑ o, pr d q2 q3 py o * lam (cnt o)

/-- `E[ℓ*(N)]`. -/
def lenLaw (d q2 q3 : ℝ) (py : Fin 6 → ℝ) (r : ℝ) : ℝ := ∑ o, pr d q2 q3 py o * lenStar r (cnt o)

/-! ### Charges -/

theorem charge_le_quarter {r R c M a : ℝ} (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4)
    (ha : 0 ≤ a) {n : ℕ} (hn : 3 ≤ n) : Single.charge r R c M a n ≤ 1/4 := by
  unfold Single.charge
  split_ifs with h3 h4
  · unfold Single.d3 Single.three
    have ht0 : 0 ≤ max 0 (min M 1.75 - a) := le_max_left _ _
    nlinarith
  · unfold Single.d4 Single.price4 Single.four Single.unspent
    have hf1 : max 0 (min M 2.60 - 2) ≤ 0.6 := max_le (by norm_num) (by
      have := min_le_right M (2.60:ℝ); linarith)
    have hf0 : 0 ≤ max 0 (min M 2.60 - 2) := le_max_left _ _
    have hu0 : 0 ≤ max 0 (min M 2 - 1 - a) := le_max_left _ _
    have hu1 : max 0 (min M 2 - 1 - a) ≤ 1 := max_le (by norm_num) (by
      have := min_le_right M (2:ℝ); linarith)
    set f := 4 - max 0 (min M 2.60 - 2) with hfdef
    set v := max 0 (min M 2 - 1 - a) with hvdef
    have hfpos : 0 < f := by linarith
    have hq : (f - v)^2/(16*f) ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hq0 : 0 ≤ (f - v)^2/(16*f) := by positivity
    nlinarith
  · unfold Single.pairCharge
    split_ifs with h2
    · omega
    · have h5 : 5 ≤ n := by omega
      have hn' : (5:ℝ) ≤ n := by exact_mod_cast h5
      have hm : (0:ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [div_le_iff₀ (by positivity)]
      nlinarith

theorem charge_le_half {r R c M a : ℝ} (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4)
    (ha : 0 ≤ a) (n : ℕ) : Single.charge r R c M a n ≤ 1/2 := by
  rcases Nat.lt_or_ge n 3 with h | h
  · have hn3 : n ≠ 3 := by omega
    have hn4 : n ≠ 4 := by omega
    unfold Single.charge Single.pairCharge
    rw [if_neg hn3, if_neg hn4]
    split_ifs with h2
    · nlinarith [sq_nonneg r]
    · interval_cases n
      · norm_num
      · norm_num
      · exact absurd rfl h2
  · exact (charge_le_quarter hR hc ha h).trans (by norm_num)

/-! ### Length charges -/

theorem length_succ_le {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    Single.lengthCharge r (n+1) ≤ Single.lengthCharge r n := by
  unfold Single.lengthCharge
  have h0 : 0 ≤ r^n := pow_nonneg hr.1 n
  have h1 : r^(n+1) ≤ r^n := by rw [pow_succ]; nlinarith
  have h2 : 0 ≤ r^(n+1) := pow_nonneg hr.1 (n+1)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ### Outcomes -/

theorem succ_le_one (o : Out) (j : Fin 8) : succ o j ≤ 1 := by
  unfold succ
  split_ifs
  · exact MatrixCorner.ind_le _
  · exact MatrixCorner.ind_le _
  · exact MatrixCorner.ind_le _
  · omega
  · omega
  · omega

theorem succ_seven (o : Out) : succ o 7 = 0 := by
  simp [succ]

theorem sum_succ (o : Out) (h : cnt o ≤ 4) : ∑ j, succ o j = cnt o := by
  obtain ⟨a, b, c, y⟩ := o
  revert h
  fin_cases y <;> cases a <;> cases b <;> cases c <;>
    simp [succ, cnt, ind, Fin.sum_univ_eight]

theorem pr_nonneg {d q2 q3 : ℝ} {py : Fin 6 → ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1)
    (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hpy : ∀ y, 0 ≤ py y) (o : Out) : 0 ≤ pr d q2 q3 py o := by
  obtain ⟨a, b, c, y⟩ := o
  unfold pr
  have e1 : 0 ≤ (if a then 1 - d else d) := by split <;> linarith
  have e2 : 0 ≤ (if b then q2 else 1 - q2) := by split <;> linarith
  have e3 : 0 ≤ (if c then q3 else 1 - q3) := by split <;> linarith
  have := hpy y
  positivity

/-! ### The pair-charge form of one outcome -/

/-- **The count bound for one outcome**, for any success pattern `Z` with `Z 7 = 0` and
`N = ∑ Z ≤ 4`, and any charges at most `1/2`, and at most `1/4` from index three on. -/
theorem quad_le (Z : Fin 8 → ℕ) (hZ : ∀ j, Z j ≤ 1) (h7 : Z 7 = 0) {N : ℕ}
    (hN : ∑ j, Z j = N) (hN4 : N ≤ 4) (ch : ℕ → ℝ) (h2 : ∀ n, ch n ≤ 1/2)
    (h3 : ∀ n, 3 ≤ n → ch n ≤ 1/4) (w : Fin 8 → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∑ j, ∑ k, w j * (if j ≠ k ∨ j = 7 then ch (2 + N - Z j - Z k) else 0) * w k ≤
      lam N * (∑ j, w j)^2 := by
  let P2 : ℝ := if N ≤ 2 then 1/2 else 1/4
  let P1 : ℝ := if N ≤ 1 then 1/2 else 1/4
  let P0 : ℝ := if N = 0 then 1/2 else 1/4
  have hP0 : 0 ≤ P0 := by dsimp only [P0]; split <;> norm_num
  let zr : Fin 8 → ℝ := fun j => (Z j : ℝ)
  let B : Fin 8 → Fin 8 → ℝ := fun j k =>
    P2 * zr j * zr k + P1 * (zr j * (1 - zr k) + (1 - zr j) * zr k) +
      P0 * (1 - zr j) * (1 - zr k) - (if j = k then P2 * zr j else 0)
  have hent : ∀ j k, (if j ≠ k ∨ j = 7 then ch (2 + N - Z j - Z k) else 0) ≤ B j k := by
    intro j k
    have hj := hZ j
    have hk := hZ k
    by_cases hjk : j ≠ k ∨ j = 7
    · rw [if_pos hjk]
      have hd : (if j = k then P2 * zr j else 0) = 0 := by
        split_ifs with e
        · have : j = 7 := by
            rcases hjk with h | h
            · exact absurd e h
            · exact h
          subst this
          simp [zr, h7]
        · rfl
      dsimp only [B]
      rw [hd]
      dsimp only [zr, P2, P1, P0]
      interval_cases hzj : Z j <;> interval_cases hzk : Z k
      · rw [show 2 + N - 0 - 0 = N + 2 by omega]
        split_ifs with hN0 hN1 hN2 <;> norm_num
        all_goals first
          | exact h2 _
          | exact h3 _ (by omega)
          | (exact absurd hN0 (by omega))
      · rw [show 2 + N - 0 - 1 = N + 1 by omega]
        split_ifs with hN0 hN1 hN2 <;> norm_num
        all_goals first
          | exact h2 _
          | exact h3 _ (by omega)
      · rw [show 2 + N - 1 - 0 = N + 1 by omega]
        split_ifs with hN0 hN1 hN2 <;> norm_num
        all_goals first
          | exact h2 _
          | exact h3 _ (by omega)
      · rw [show 2 + N - 1 - 1 = N by omega]
        split_ifs with hN0 hN1 hN2 <;> norm_num
        all_goals first
          | exact h2 _
          | exact h3 _ (by omega)
    · rw [if_neg hjk]
      push_neg at hjk
      obtain ⟨e, _⟩ := hjk
      subst e
      dsimp only [B, zr]
      rw [if_pos rfl]
      interval_cases hzj : Z j
      · norm_num; exact hP0
      · norm_num
  have hle : ∑ j, ∑ k, w j * (if j ≠ k ∨ j = 7 then ch (2 + N - Z j - Z k) else 0) * w k ≤
      ∑ j, ∑ k, w j * B j k * w k :=
    sum_le_sum fun j _ => sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hent j k) (hw j)) (hw k)
  have hform : ∑ j, ∑ k, w j * B j k * w k =
      P2 * (∑ j, zr j * w j)^2 + 2 * P1 * (∑ j, zr j * w j) * (∑ j, (1 - zr j) * w j) +
        P0 * (∑ j, (1 - zr j) * w j)^2 - P2 * ∑ j, zr j * w j^2 := by
    dsimp only [B]
    simp only [Fin.sum_univ_eight]
    simp
    ring
  have hT : (∑ j, zr j * w j) + (∑ j, (1 - zr j) * w j) = ∑ j, w j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hz0 : ∀ j, 0 ≤ zr j := fun j => Nat.cast_nonneg _
  have hz1 : ∀ j, zr j ≤ 1 := fun j => by
    have := hZ j
    dsimp only [zr]
    exact_mod_cast this
  have hx : 0 ≤ ∑ j, zr j * w j := sum_nonneg fun j _ => mul_nonneg (hz0 j) (hw j)
  have hy : 0 ≤ ∑ j, (1 - zr j) * w j :=
    sum_nonneg fun j _ => mul_nonneg (by linarith [hz1 j]) (hw j)
  have hS : 0 ≤ ∑ j, zr j * w j^2 := sum_nonneg fun j _ => mul_nonneg (hz0 j) (sq_nonneg _)
  have hCS : (∑ j, zr j * w j)^2 ≤ (N:ℝ) * ∑ j, zr j * w j^2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := univ)
      (r := fun j => zr j * w j) (f := zr) (g := fun j => zr j * w j^2)
      (fun j _ => hz0 j) (fun j _ => mul_nonneg (hz0 j) (sq_nonneg _))
      (fun j _ => le_of_eq (by ring))
    have hsum : ∑ j, zr j = (N:ℝ) := by
      dsimp only [zr]
      rw [← hN]
      push_cast
      rfl
    rwa [hsum] at h
  refine hle.trans ?_
  rw [hform, ← hT]
  set x := ∑ j, zr j * w j
  set y := ∑ j, (1 - zr j) * w j
  set S := ∑ j, zr j * w j^2
  dsimp only [P2, P1, P0]
  interval_cases N <;> simp only [lam] <;> norm_num at hCS ⊢ <;> nlinarith [sq_nonneg (x - y/2)]

/-- The pair-charge form of one outcome is at most `λ(N)·T²`. -/
theorem chg_form_le {r R c M a : ℝ} (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4) (ha : 0 ≤ a)
    (o : Out) {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) :
    ∑ j, ∑ k, u z j * chg r R c M a o j k * u z k ≤ lam (cnt o) * (∑ j, z j)^2 := by
  by_cases h5 : 5 ≤ cnt o
  · have hl : lam (cnt o) = 5/36 := by
      unfold lam
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hl, ← u_sum z, sq, sum_mul_sum, mul_sum]
    refine le_of_eq (sum_congr rfl fun j _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold chg
    rw [if_pos h5]
    ring
  · have h4 : cnt o ≤ 4 := by omega
    have e : ∀ j k, chg r R c M a o j k =
        (if j ≠ k ∨ j = 7 then Single.charge r R c M a (2 + cnt o - succ o j - succ o k) else 0) := by
      intro j k
      unfold chg
      rw [if_neg h5]
    simp_rw [e]
    rw [← u_sum z]
    exact quad_le (succ o) (succ_le_one o) (succ_seven o) (sum_succ o h4) h4 _
      (charge_le_half hR hc ha) (fun n hn => charge_le_quarter hR hc ha hn) (u z) (u_nonneg hz)

/-- **The count bound for every law.** -/
theorem qC_le_count {d q2 q3 r R c M a : ℝ} {py : Fin 6 → ℝ} (hd : 0 ≤ d ∧ d ≤ 1)
    (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hpy : ∀ y, 0 ≤ py y)
    (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4) (ha : 0 ≤ a) {z : Fin 8 → ℝ}
    (hz : ∀ j, 0 ≤ z j) :
    qC d q2 q3 py r R c M a z ≤ countLaw d q2 q3 py * (∑ j, z j)^2 := by
  unfold qC countLaw
  rw [sum_mul]
  refine sum_le_sum fun o _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (chg_form_le hR hc ha o hz) (pr_nonneg hd h2 h3 hpy o)

/-- `qC` through the expected charge matrix. -/
theorem qC_eq (d q2 q3 : ℝ) (py : Fin 6 → ℝ) (r R c M a : ℝ) (z : Fin 8 → ℝ) :
    qC d q2 q3 py r R c M a z = ∑ j, ∑ k, u z j * Echg d q2 q3 py r R c M a j k * u z k := by
  unfold qC Echg
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun o _ => by ring

/-- **The max-entry bound.** -/
theorem qC_le_entry {d q2 q3 r R c M a X : ℝ} {py : Fin 6 → ℝ} {z : Fin 8 → ℝ}
    (hz : ∀ j, 0 ≤ z j) (hX : ∀ j k, Echg d q2 q3 py r R c M a j k ≤ X) :
    qC d q2 q3 py r R c M a z ≤ X * (∑ j, z j)^2 := by
  rw [qC_eq, ← u_sum z, sq, sum_mul_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hX j k) (u_nonneg hz j))
    (u_nonneg hz k)
  linarith

/-! ### The length part -/

theorem form_split (b r R c M a : ℝ) (o : Out) (z : Fin 8 → ℝ) :
    form b r R c M a o z = b * (∑ j, ∑ k, u z j * chg r R c M a o j k * u z k) +
      (∑ k, u z k) * ∑ j, u z j * len r o j := by
  unfold form ent
  have hsym : (∑ j, ∑ k, u z j * len r o k * u z k) = ∑ j, ∑ k, u z j * len r o j * u z k := by
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hB : (∑ j, ∑ k, u z j * len r o j * u z k) = (∑ k, u z k) * ∑ j, u z j * len r o j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  calc ∑ j, ∑ k, u z j * (b * chg r R c M a o j k + (len r o j + len r o k) / 2) * u z k
      = ∑ j, ∑ k, (b * (u z j * chg r R c M a o j k * u z k) +
          (u z j * len r o j * u z k + u z j * len r o k * u z k) / 2) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ = b * (∑ j, ∑ k, u z j * chg r R c M a o j k * u z k) +
          ((∑ j, ∑ k, u z j * len r o j * u z k) + (∑ j, ∑ k, u z j * len r o k * u z k)) / 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, add_div]
    _ = _ := by rw [hsym, hB]; ring

/-- **The length part is linear in `u`.** -/
theorem qf_split (d q2 q3 : ℝ) (py : Fin 6 → ℝ) (b r R c M a : ℝ) (z : Fin 8 → ℝ) :
    qf d q2 q3 py b r R c M a z =
      b * qC d q2 q3 py r R c M a z + (∑ j, z j) * ∑ j, u z j * Elen d q2 q3 py r j := by
  have e1 : ∀ o, pr d q2 q3 py o * form b r R c M a o z =
      b * (pr d q2 q3 py o * ∑ j, ∑ k, u z j * chg r R c M a o j k * u z k) +
      (∑ j, z j) * ∑ j, u z j * (pr d q2 q3 py o * len r o j) := by
    intro o
    rw [form_split, u_sum z, mul_add]
    congr 1
    · ring
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : (∑ o, ∑ j, u z j * (pr d q2 q3 py o * len r o j)) =
      ∑ j, u z j * Elen d q2 q3 py r j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by unfold Elen; rw [Finset.mul_sum]
  unfold qf qC
  rw [Finset.sum_congr rfl (fun o _ => e1 o), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, e2]

theorem len_le_star {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (o : Out) (j : Fin 8) :
    len r o j ≤ lenStar r (cnt o) := by
  unfold len lenStar
  by_cases h5 : 5 ≤ cnt o
  · rw [if_pos h5, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h5]
    have h4 : cnt o ≤ 4 := by omega
    have hj : succ o j ≤ cnt o := by
      rw [← sum_succ o h4]
      exact single_le_sum (fun i _ => Nat.zero_le _) (mem_univ j)
    have hs := succ_le_one o j
    by_cases h0 : cnt o = 0
    · rw [if_pos h0]
      have e : 1 + cnt o - succ o j = 1 := by omega
      rw [e]
      unfold Single.lengthCharge
      norm_num
    · rw [if_neg h0, if_pos h4]
      rcases Nat.eq_zero_or_pos (succ o j) with hz | hz
      · rw [show 1 + cnt o - succ o j = cnt o + 1 by omega]
        exact length_succ_le hr (by omega)
      · rw [show 1 + cnt o - succ o j = cnt o by omega]

theorem Elen_le {d q2 q3 r : ℝ} {py : Fin 6 → ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1)
    (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hpy : ∀ y, 0 ≤ py y) (hr : 0 ≤ r ∧ r ≤ 1) (j : Fin 8) :
    Elen d q2 q3 py r j ≤ lenLaw d q2 q3 py r :=
  sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (len_le_star hr o j) (pr_nonneg hd h2 h3 hpy o)

/-! ### The matrix test -/

/-- **(ext:matrix) from one scalar condition.** For every law of the remaining count, at any
endpoint `r ∈ [0,1]` and any table with `R ≤ 1/3`, `c ≤ 1/4`, `a ≥ 0`: the matrix
`A·𝟙𝟙ᵀ − p M E[Bᵀ R B]` is nonnegative on the nonnegative orthant as soon as
`p M (b X + Y) ≤ A`, where `X` is `Λ = E[λ(N)]` or bounds the expected charge entries, and `Y` is
`E[ℓ*(N)]` or bounds the expected length charges. -/
theorem law_test {d q2 q3 b r R c M a p A X Y : ℝ} {py : Fin 6 → ℝ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hpy : ∀ y, 0 ≤ py y)
    (hb : 0 ≤ b) (hr : 0 ≤ r ∧ r ≤ 1) (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4)
    (ha : 0 ≤ a) (hpM : 0 ≤ p * M)
    (hX : countLaw d q2 q3 py ≤ X ∨ ∀ j k, Echg d q2 q3 py r R c M a j k ≤ X)
    (hY : lenLaw d q2 q3 py r ≤ Y ∨ ∀ j, Elen d q2 q3 py r j ≤ Y)
    (cond : p * M * (b * X + Y) ≤ A) {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) :
    0 ≤ A * (∑ j, z j)^2 - p * M * qf d q2 q3 py b r R c M a z := by
  have hT2 : 0 ≤ (∑ j, z j)^2 := sq_nonneg _
  have hT : 0 ≤ ∑ j, z j := sum_nonneg fun j _ => hz j
  have hC : qC d q2 q3 py r R c M a z ≤ X * (∑ j, z j)^2 := by
    rcases hX with hX | hX
    · exact (qC_le_count hd h2 h3 hpy hR hc ha hz).trans
        (mul_le_mul_of_nonneg_right hX hT2)
    · exact qC_le_entry hz hX
  have hY' : ∀ j, Elen d q2 q3 py r j ≤ Y := by
    rcases hY with hY | hY
    · exact fun j => (Elen_le hd h2 h3 hpy hr j).trans hY
    · exact hY
  have hL : (∑ j, z j) * ∑ j, u z j * Elen d q2 q3 py r j ≤ Y * (∑ j, z j)^2 := by
    have : ∑ j, u z j * Elen d q2 q3 py r j ≤ ∑ j, u z j * Y :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hY' j) (u_nonneg hz j)
    rw [← sum_mul, u_sum z] at this
    nlinarith
  rw [qf_split]
  have hq : b * qC d q2 q3 py r R c M a z + (∑ j, z j) * ∑ j, u z j * Elen d q2 q3 py r j ≤
      (b * X + Y) * (∑ j, z j)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hC hb]
  nlinarith [mul_le_mul_of_nonneg_left hq hpM, mul_le_mul_of_nonneg_right cond hT2]

end Reservations.Exterior.MatrixLaw
