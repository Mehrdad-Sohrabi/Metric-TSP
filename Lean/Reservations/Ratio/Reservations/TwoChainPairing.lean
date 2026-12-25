import Reservations.AdmissibleInners

/-!
# Advance purchases for rule (iii): pairing the flexible mass along two chains

At a special wall of rule (iii) the admissible inners form at most two chains
(`Admissible.two_chains`, `Twins.chain_budgets`). Order the flexible directions
so that every left inner is a prefix and every right inner a suffix, and lay
their masses `m 0, m 1, …` out consecutively on `[0, M)`. The draft
(§"A comparison for the directed cover", rule (iii)) buys, for `0 < z < d_L`,
an auxiliary arc from the head at position `z` to the tail at `M - d_R - z`,
and for `0 < z < d_R` one from the head at `M - z` to the tail at `d_L + z`,
omitting pairs inside one direction.

Here `L` and `R` stand for `d_L` and `d_R`, and `pair i k` is the volume bought
from head direction `i` to tail direction `k`. We prove:

* `left_cover`: a prefix of `t` directions with `δ ≤ m(I)`, `δ ≤ L` and
  `δ + R ≤ m(Y)` receives at least `δ` from the remaining directions;
* `right_cover`: symmetrically for suffixes;
* `usage`: every direction is used, as head or tail, by at most its mass, so
  the four position ranges are disjoint once `2(L + R) ≤ M`;
* `volume_le`: the total volume is at most `L + R`;
* `cost_le`: if a pair costs at most `base + ex i + ex k` with nonnegative
  excesses, the purchases cost at most `base·(L + R) + ∑ ex i · m i`. With
  `L + R ≤ e/2` this is the draft's `s⁺e + ∑_j m_j (s_j - s⁺)` per unit `J`.

Positions are handled through `ov a b c d`, the length of `[a,b) ∩ [c,d)`.
-/
noncomputable section
namespace Reservations.TwoChain
open Finset

/-- The length of `[a,b) ∩ [c,d)`. -/
def ov (a b c d : ℝ) : ℝ := max 0 (min b d - max a c)

theorem ov_nonneg (a b c d : ℝ) : 0 ≤ ov a b c d := le_max_left _ _

theorem ov_comm (a b c d : ℝ) : ov a b c d = ov c d a b := by
  unfold ov
  rw [min_comm b d,max_comm a c]

theorem ov_le {a b : ℝ} (c d : ℝ) (h : a ≤ b) : ov a b c d ≤ b - a := by
  unfold ov
  refine max_le (by linarith) ?_
  have := min_le_left b d
  have := le_max_left a c
  linarith

theorem ov_self (a b c : ℝ) : ov a b c c = 0 := by
  unfold ov
  apply max_eq_left
  have := min_le_right b c
  have := le_max_right a c
  linarith

/-- Reflecting both intervals in `K/2` keeps the length of the intersection. -/
theorem ov_reflect (K a b c d : ℝ) : ov a b (K - d) (K - c) = ov (K - b) (K - a) c d := by
  unfold ov
  have h1 : min b (K - c) = K - max (K - b) c := by
    rw [← min_sub_sub_left,sub_sub_cancel]
  have h2 : max a (K - d) = K - min (K - a) d := by
    rw [← max_sub_sub_left,sub_sub_cancel]
  rw [h1,h2]
  congr 1
  ring

theorem ov_split_left {a m b : ℝ} (c d : ℝ) (h1 : a ≤ m) (h2 : m ≤ b) :
    ov a b c d = ov a m c d + ov m b c d := by
  unfold ov
  rcases le_total d c with hdc|hcd
  · have e1 : min b d - max a c ≤ 0 := by
      have := min_le_right b d
      have := le_max_right a c
      linarith
    have e2 : min m d - max a c ≤ 0 := by
      have := min_le_right m d
      have := le_max_right a c
      linarith
    have e3 : min b d - max m c ≤ 0 := by
      have := min_le_right b d
      have := le_max_right m c
      linarith
    rw [max_eq_left e1,max_eq_left e2,max_eq_left e3]
    ring
  rcases le_total m c with hmc|hcm
  · have e2 : min m d - max a c ≤ 0 := by
      have := min_le_left m d
      have := le_max_right a c
      linarith
    rw [max_eq_left e2,max_eq_right (h1.trans hmc),max_eq_right hmc]
    ring
  rcases le_total d m with hdm|hmd
  · have e3 : min b d - max m c ≤ 0 := by
      have := min_le_right b d
      have := le_max_left m c
      linarith
    rw [max_eq_left e3,min_eq_right (hdm.trans h2),min_eq_right hdm]
    ring
  · have p1 : 0 ≤ m - max a c := by
      have := max_le h1 hcm
      linarith
    have p2 : 0 ≤ min b d - m := by
      have := le_min h2 hmd
      linarith
    rw [min_eq_left hmd,max_eq_left hcm,max_eq_right p1,max_eq_right p2,
      max_eq_right (show (0:ℝ) ≤ min b d - max a c by linarith)]
    ring

theorem ov_split_right (a b : ℝ) {c m d : ℝ} (h1 : c ≤ m) (h2 : m ≤ d) :
    ov a b c d = ov a b c m + ov a b m d := by
  rw [ov_comm,ov_split_left a b h1 h2,ov_comm c m,ov_comm m d]

theorem ov_mono_right (a b : ℝ) {c c' d d' : ℝ} (hc : c' ≤ c) (hd : d ≤ d') :
    ov a b c d ≤ ov a b c' d' := by
  unfold ov
  refine max_le_max le_rfl ?_
  have := min_le_min_left b hd
  have := max_le_max_left a hc
  linarith

/-- Lengths add up along consecutive intervals. -/
theorem sum_ov {F : ℕ → ℝ} (mono : Monotone F) (a b : ℝ) {lo hi : ℕ} (h : lo ≤ hi) :
    ∑ k ∈ Ico lo hi, ov a b (F k) (F (k+1)) = ov a b (F lo) (F hi) := by
  induction hi, h using Nat.le_induction with
  | base => rw [Ico_self,sum_empty,ov_self]
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk,ih,← ov_split_right a b (mono hk) (mono (Nat.le_succ k))]

theorem sum_ov_reflect {F : ℕ → ℝ} (mono : Monotone F) (K a b : ℝ) {lo hi : ℕ} (h : lo ≤ hi) :
    ∑ k ∈ Ico lo hi, ov a b (K - F (k+1)) (K - F k) = ov a b (K - F hi) (K - F lo) := by
  rw [show (∑ k ∈ Ico lo hi, ov a b (K - F (k+1)) (K - F k)) =
      ∑ k ∈ Ico lo hi, ov (K - b) (K - a) (F k) (F (k+1)) from
    sum_congr rfl fun k _ => ov_reflect _ _ _ _ _,sum_ov mono _ _ h,ov_reflect]

theorem sum_ov_left {G : ℕ → ℝ} (mono : Monotone G) (c d : ℝ) {lo hi : ℕ} (h : lo ≤ hi) :
    ∑ i ∈ Ico lo hi, ov (G i) (G (i+1)) c d = ov (G lo) (G hi) c d := by
  rw [show (∑ i ∈ Ico lo hi, ov (G i) (G (i+1)) c d) =
      ∑ i ∈ Ico lo hi, ov c d (G i) (G (i+1)) from
    sum_congr rfl fun i _ => ov_comm _ _ _ _,sum_ov mono c d h,ov_comm]

theorem min_diff {a b : ℝ} (L : ℝ) (h0 : 0 ≤ a) (hab : a ≤ b) :
    min b L - min a L = ov a b 0 L := by
  unfold ov
  rw [max_eq_left h0]
  rcases le_total a L with haL|hLa
  · rw [min_eq_left haL,max_eq_right (show (0:ℝ) ≤ min b L - a from
      sub_nonneg.mpr (le_min hab haL))]
  · rw [min_eq_right hLa,min_eq_right (hLa.trans hab),sub_self,
      max_eq_left (show L - a ≤ 0 by linarith)]

theorem max_diff {a b : ℝ} (C M : ℝ) (hab : a ≤ b) (hbM : b ≤ M) :
    max b C - max a C = ov a b C M := by
  unfold ov
  rw [min_eq_left hbM]
  rcases le_total b C with hbC|hCb
  · rw [max_eq_right hbC,max_eq_right (hab.trans hbC),sub_self,
      max_eq_left (show b - C ≤ 0 by linarith)]
  · rw [max_eq_left hCb,max_eq_right (show (0:ℝ) ≤ b - max a C from
      sub_nonneg.mpr (max_le hab hCb))]

/-- The flexible directions with their masses, laid out on `[0, M)`, and the two
maximal deficits `L = d_L` and `R = d_R`. -/
structure Data where
  N : ℕ
  m : ℕ → ℝ
  L : ℝ
  R : ℝ
  nn : ∀ k, 0 ≤ m k
  hL : 0 ≤ L
  hR : 0 ≤ R
  fit : 2 * (L + R) ≤ ∑ j ∈ range N, m j

namespace Data
variable (P : Data)

/-- Start of the `k`-th direction. -/
def pos (k : ℕ) : ℝ := ∑ j ∈ range k, P.m j

/-- Total flexible mass. -/
def M : ℝ := P.pos P.N

theorem pos_zero : P.pos 0 = 0 := by simp [pos]

theorem pos_succ (k : ℕ) : P.pos (k+1) = P.pos k + P.m k := sum_range_succ _ _

theorem pos_mono : Monotone P.pos :=
  monotone_nat_of_le_succ fun k => by rw [pos_succ]; linarith [P.nn k]

theorem pos_nonneg (k : ℕ) : 0 ≤ P.pos k := by
  have := P.pos_mono (Nat.zero_le k)
  rwa [pos_zero] at this

theorem pos_le (k : ℕ) (hk : k ≤ P.N) : P.pos k ≤ P.M := P.pos_mono hk

theorem fit' : 2 * (P.L + P.R) ≤ P.M := P.fit

/-- Head positions of the first family, clipped to `[0, L)`. -/
def g (i : ℕ) : ℝ := min (P.pos i) P.L

/-- Head positions of the second family, clipped to `[M - R, M)`. -/
def h (i : ℕ) : ℝ := max (P.pos i) (P.M - P.R)

theorem g_mono : Monotone P.g := fun _ _ hij => min_le_min_right _ (P.pos_mono hij)

theorem h_mono : Monotone P.h := fun _ _ hij => max_le_max_right _ (P.pos_mono hij)

theorem g_zero : P.g 0 = 0 := by rw [g,pos_zero,min_eq_left P.hL]

theorem h_zero : P.h 0 = P.M - P.R := by
  rw [h,pos_zero,max_eq_right]
  linarith [P.fit',P.hL,P.hR]

theorem g_top : P.g P.N = P.L := by
  rw [g,min_eq_right]
  change P.L ≤ P.M
  linarith [P.fit',P.hL,P.hR]

theorem h_top : P.h P.N = P.M := by
  have : P.M - P.R ≤ P.pos P.N := by
    change P.M - P.R ≤ P.M
    linarith [P.hR]
  rw [h,max_eq_left this]
  rfl

/-- First family: heads at `z`, tails at `M - R - z`, for `0 < z < L`. -/
def first (i k : ℕ) : ℝ := ov (P.g i) (P.g (i+1)) (P.M - P.R - P.pos (k+1)) (P.M - P.R - P.pos k)

/-- Second family: heads at `M - z`, tails at `L + z`, for `0 < z < R`. -/
def second (i k : ℕ) : ℝ := ov (P.h i) (P.h (i+1)) (P.M + P.L - P.pos (k+1)) (P.M + P.L - P.pos k)

/-- The volume bought from head direction `i` to tail direction `k`; pairs inside one
direction are omitted. -/
def pair (i k : ℕ) : ℝ := if i = k then 0 else P.first i k + P.second i k

theorem pair_nonneg (i k : ℕ) : 0 ≤ P.pair i k := by
  unfold pair
  split_ifs
  · exact le_rfl
  · exact add_nonneg (ov_nonneg _ _ _ _) (ov_nonneg _ _ _ _)

theorem pair_le (i k : ℕ) : P.pair i k ≤ P.first i k + P.second i k := by
  unfold pair
  split_ifs
  · exact add_nonneg (ov_nonneg _ _ _ _) (ov_nonneg _ _ _ _)
  · exact le_rfl

theorem pair_ne {i k : ℕ} (hik : i ≠ k) : P.pair i k = P.first i k + P.second i k := by
  simp [pair,hik]

/-- A left inner made of the first `t` directions receives at least its deficit `δ` from
the other directions, provided `δ ≤ m(I)`, `δ ≤ L` and `δ + R ≤ m(Y)`. -/
theorem left_cover {t : ℕ} (ht : t ≤ P.N) {δ : ℝ} (h1 : δ ≤ P.pos t) (h2 : δ ≤ P.L)
    (h3 : δ + P.R ≤ P.M - P.pos t) :
    δ ≤ ∑ i ∈ range t, ∑ k ∈ Ico t P.N, P.pair i k := by
  have step : ∀ i ∈ range t, ov (P.g i) (P.g (i+1)) (P.M - P.R - P.pos P.N) (P.M - P.R - P.pos t) ≤
      ∑ k ∈ Ico t P.N, P.pair i k := by
    intro i hi
    have hit : i < t := mem_range.mp hi
    rw [← sum_ov_reflect P.pos_mono (P.M - P.R) _ _ ht]
    refine sum_le_sum fun k hk => ?_
    have hk' : t ≤ k := (mem_Ico.mp hk).1
    rw [P.pair_ne (by omega)]
    exact le_add_of_nonneg_right (ov_nonneg _ _ _ _)
  refine le_trans ?_ (sum_le_sum step)
  rw [range_eq_Ico,sum_ov_left P.g_mono _ _ (Nat.zero_le t),g_zero]
  have hM : P.pos P.N = P.M := rfl
  unfold ov
  refine le_trans ?_ (le_max_right _ _)
  rw [hM,show P.M - P.R - P.M = -P.R by ring,max_eq_left (by linarith [P.hR] : -P.R ≤ 0),sub_zero]
  exact le_min (le_min h1 h2) (by linarith)

/-- A right inner made of the directions from `t` on receives at least its deficit `δ`,
provided `δ ≤ m(I)`, `δ ≤ R` and `δ + L ≤ m(Y)`. -/
theorem right_cover {t : ℕ} (ht : t ≤ P.N) {δ : ℝ} (h1 : δ ≤ P.M - P.pos t) (h2 : δ ≤ P.R)
    (h3 : δ + P.L ≤ P.pos t) :
    δ ≤ ∑ i ∈ Ico t P.N, ∑ k ∈ range t, P.pair i k := by
  have step : ∀ i ∈ Ico t P.N, ov (P.h i) (P.h (i+1)) (P.M + P.L - P.pos t) (P.M + P.L - P.pos 0) ≤
      ∑ k ∈ range t, P.pair i k := by
    intro i hi
    have hit : t ≤ i := (mem_Ico.mp hi).1
    rw [range_eq_Ico,← sum_ov_reflect P.pos_mono (P.M + P.L) _ _ (Nat.zero_le t)]
    refine sum_le_sum fun k hk => ?_
    have hk' : k < t := (mem_Ico.mp hk).2
    rw [P.pair_ne (by omega)]
    exact le_add_of_nonneg_left (ov_nonneg _ _ _ _)
  refine le_trans ?_ (sum_le_sum step)
  rw [sum_ov_left P.h_mono _ _ ht,h_top,pos_zero,sub_zero]
  unfold ov
  refine le_trans ?_ (le_max_right _ _)
  rw [min_eq_left (by linarith [P.hL] : P.M ≤ P.M + P.L)]
  have := max_le (max_le (show P.pos t ≤ P.M - δ by linarith) (show P.M - P.R ≤ P.M - δ by linarith))
    (show P.M + P.L - P.pos t ≤ P.M - δ by linarith)
  unfold h
  linarith

/-- Every direction is used, as a head or as a tail, at most by its mass. -/
theorem usage {i : ℕ} (hi : i < P.N) :
    ∑ k ∈ range P.N, P.pair i k + ∑ k ∈ range P.N, P.pair k i ≤ P.m i := by
  have hiN : i + 1 ≤ P.N := hi
  have a0 := P.pos_nonneg i
  have a1 : P.pos i ≤ P.pos (i+1) := P.pos_mono (Nat.le_succ i)
  have a2 : P.pos (i+1) ≤ P.M := P.pos_le _ hiN
  have fit := P.fit'
  have hL := P.hL
  have hR := P.hR
  -- the four sums, each bounded by the length of one range of positions
  have s1 : ∑ k ∈ range P.N, P.first i k ≤ ov (P.pos i) (P.pos (i+1)) 0 P.L := by
    unfold first
    rw [range_eq_Ico,sum_ov_reflect P.pos_mono _ _ _ (Nat.zero_le _),← min_diff P.L a0 a1]
    exact ov_le _ _ (P.g_mono (Nat.le_succ i))
  have s2 : ∑ k ∈ range P.N, P.second i k ≤ ov (P.pos i) (P.pos (i+1)) (P.M - P.R) P.M := by
    unfold second
    rw [range_eq_Ico,sum_ov_reflect P.pos_mono _ _ _ (Nat.zero_le _),← max_diff (P.M - P.R) P.M a1 a2]
    exact ov_le _ _ (P.h_mono (Nat.le_succ i))
  have s3 : ∑ k ∈ range P.N, P.first k i = ov (P.pos i) (P.pos (i+1)) (P.M - P.R - P.L) (P.M - P.R) := by
    unfold first
    rw [range_eq_Ico,sum_ov_left P.g_mono _ _ (Nat.zero_le _),g_zero,g_top,ov_reflect,ov_comm]
    congr 1 <;> ring
  have s4 : ∑ k ∈ range P.N, P.second k i = ov (P.pos i) (P.pos (i+1)) P.L (P.L + P.R) := by
    unfold second
    rw [range_eq_Ico,sum_ov_left P.h_mono _ _ (Nat.zero_le _),h_zero,h_top,ov_reflect,ov_comm]
    congr 1 <;> ring
  have u1 : ∑ k ∈ range P.N, P.pair i k ≤
      ∑ k ∈ range P.N, P.first i k + ∑ k ∈ range P.N, P.second i k := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ => P.pair_le i k
  have u2 : ∑ k ∈ range P.N, P.pair k i ≤
      ∑ k ∈ range P.N, P.first k i + ∑ k ∈ range P.N, P.second k i := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ => P.pair_le k i
  -- the four ranges `[0,L)`, `[L,L+R)`, `[M-R-L,M-R)`, `[M-R,M)` are disjoint
  set a := P.pos i
  set b := P.pos (i+1)
  have t1 := ov_split_right a b (show (0:ℝ) ≤ P.L from hL) (show P.L ≤ P.L + P.R by linarith)
  have t2 := ov_split_right a b (show P.M - P.R - P.L ≤ P.M - P.R by linarith)
    (show P.M - P.R ≤ P.M by linarith)
  have t3 := ov_split_right a b (show (0:ℝ) ≤ P.L + P.R by linarith)
    (show P.L + P.R ≤ P.M - P.R - P.L by linarith)
  have t4 := ov_split_right a b (show (0:ℝ) ≤ P.M - P.R - P.L by linarith)
    (show P.M - P.R - P.L ≤ P.M by linarith)
  have mid := ov_nonneg a b (P.L + P.R) (P.M - P.R - P.L)
  have whole := ov_le 0 P.M a1
  have hm : b - a = P.m i := by
    simp only [a,b,pos_succ]
    ring
  linarith

/-- The total volume is at most `L + R`. -/
theorem volume_le : ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k ≤ P.L + P.R := by
  have hL := P.hL
  have hR := P.hR
  have e1 : ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.first i k ≤ P.L := by
    unfold first
    have : ∀ i ∈ range P.N, ∑ k ∈ range P.N, ov (P.g i) (P.g (i+1)) (P.M - P.R - P.pos (k+1))
        (P.M - P.R - P.pos k) = ov (P.g i) (P.g (i+1)) (P.M - P.R - P.pos P.N) (P.M - P.R - P.pos 0) :=
      fun i _ => by rw [range_eq_Ico,sum_ov_reflect P.pos_mono _ _ _ (Nat.zero_le _)]
    rw [sum_congr rfl this,range_eq_Ico,sum_ov_left P.g_mono _ _ (Nat.zero_le _),g_zero,g_top]
    have := ov_le (P.M - P.R - P.pos P.N) (P.M - P.R - P.pos 0) hL
    linarith
  have e2 : ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.second i k ≤ P.R := by
    unfold second
    have : ∀ i ∈ range P.N, ∑ k ∈ range P.N, ov (P.h i) (P.h (i+1)) (P.M + P.L - P.pos (k+1))
        (P.M + P.L - P.pos k) = ov (P.h i) (P.h (i+1)) (P.M + P.L - P.pos P.N) (P.M + P.L - P.pos 0) :=
      fun i _ => by rw [range_eq_Ico,sum_ov_reflect P.pos_mono _ _ _ (Nat.zero_le _)]
    rw [sum_congr rfl this,range_eq_Ico,sum_ov_left P.h_mono _ _ (Nat.zero_le _),h_zero,h_top]
    have := ov_le (P.M + P.L - P.pos P.N) (P.M + P.L - P.pos 0) (show P.M - P.R ≤ P.M by linarith)
    linarith
  have u : ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k ≤
      ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.first i k +
        ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.second i k := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ => P.pair_le i k
  linarith

/-- If a pair costs at most `base + ex i + ex k`, the purchases cost at most
`base·(L + R) + ∑ ex i · m i`. -/
theorem cost_le (w : ℕ → ℕ → ℝ) (base : ℝ) (ex : ℕ → ℝ) (hb : 0 ≤ base) (hex : ∀ i, 0 ≤ ex i)
    (hw : ∀ i < P.N, ∀ k < P.N, i ≠ k → w i k ≤ base + ex i + ex k) :
    ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k * w i k ≤
      base * (P.L + P.R) + ∑ i ∈ range P.N, ex i * P.m i := by
  have step : ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k * w i k ≤
      ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k * (base + ex i + ex k) := by
    refine sum_le_sum fun i hi => sum_le_sum fun k hk => ?_
    by_cases hik : i = k
    · rw [show P.pair i k = 0 by simp [pair,hik]]
      simp
    · exact mul_le_mul_of_nonneg_left (hw i (mem_range.mp hi) k (mem_range.mp hk) hik)
        (P.pair_nonneg i k)
  have expand : ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k * (base + ex i + ex k) =
      base * ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k +
        ∑ i ∈ range P.N, ex i * (∑ k ∈ range P.N, P.pair i k + ∑ k ∈ range P.N, P.pair k i) := by
    have swap : ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k * ex k =
        ∑ i ∈ range P.N, ∑ k ∈ range P.N, ex i * P.pair k i := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => mul_comm _ _
    have e1 : ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k * (base + ex i + ex k) =
        ∑ i ∈ range P.N, ∑ k ∈ range P.N, (base * P.pair i k + ex i * P.pair i k) +
        ∑ i ∈ range P.N, ∑ k ∈ range P.N, P.pair i k * ex k := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun k _ => by ring
    rw [e1,swap]
    simp only [mul_add,mul_sum,sum_add_distrib]
    ring
  have vol := P.volume_le
  have use : ∑ i ∈ range P.N, ex i * (∑ k ∈ range P.N, P.pair i k + ∑ k ∈ range P.N, P.pair k i) ≤
      ∑ i ∈ range P.N, ex i * P.m i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (P.usage (mem_range.mp hi)) (hex i)
  have b := mul_le_mul_of_nonneg_left vol hb
  linarith

end Data
end Reservations.TwoChain
