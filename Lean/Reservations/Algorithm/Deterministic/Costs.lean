module

public import Deterministic.Euler
public import MetricTSP.Algorithm.Edges
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
## Exact rational input

Each distance has its own denominator. We compute one common multiplier for all
the entries. The LP point itself is never rounded or rescaled. The output list
is charged using the original rational edge costs, including its closing edge.
-/

@[expose] public section

namespace Reservations
open MetricTSP

abbrev MatrixInput := ℕ × List ℚ
abbrev Prices (n : ℕ) := Sym2 (Fin n) → ℚ

structure Metric {n : ℕ} (c : Prices n) : Prop where
  nonneg : ∀ e, 0 ≤ c e
  diag : ∀ v, c s(v,v) = 0
  triangle : ∀ i j k, c s(i,k) ≤ c s(i,j) + c s(j,k)

def table {n : ℕ} (c : Prices n) : List ℚ :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => c s(i,j)

def input {n : ℕ} (c : Prices n) : MatrixInput := (n, table c)

def multiplier (qs : List ℚ) : ℕ := (qs.map Rat.den).prod

def clearEntry (D : ℕ) (q : ℚ) : ℕ := q.num.toNat * (D / q.den)

def normalize (p : MatrixInput) : List ℕ :=
  p.1 :: p.2.map (clearEntry (multiplier p.2))

def intMatrix {n : ℕ} (c : Prices n) (i j : Fin n) : ℕ :=
  clearEntry (multiplier (table c)) (c s(i,j))

def realCost {n : ℕ} (c : Prices n) (e : Sym2 (Fin n)) : ℝ := c e

noncomputable def cycleCost {n : ℕ} (c : Prices n) {t : List ℕ} (ht : IsTour n t) : ℝ :=
  ∑ e ∈ cycleEdges (tourEquiv ht), realCost c e

theorem multiplier_pos (qs : List ℚ) : 0 < multiplier qs := by
  unfold multiplier
  induction qs with
  | nil => simp
  | cons a l ih => exact Nat.mul_pos a.den_pos ih

theorem clearEntry_spec {q : ℚ} (hq : 0 ≤ q) {qs : List ℚ} (hm : q ∈ qs) :
    (clearEntry (multiplier qs) q : ℚ) = (multiplier qs : ℚ) * q := by
  have hd : q.den ∣ multiplier qs := List.dvd_prod (List.mem_map.mpr ⟨q, hm, rfl⟩)
  have hD : (q.den : ℚ) * ((multiplier qs / q.den : ℕ) : ℚ) = (multiplier qs : ℚ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
  have hz : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  have hq' := (div_eq_iff hz).mp q.num_div_den
  unfold clearEntry
  rw [Nat.cast_mul, hnum, hq', mul_assoc, hD, mul_comm]

theorem normalize_input {n : ℕ} (c : Prices n) :
    normalize (input c) = instanceList (intMatrix c) := by
  simp only [normalize, input, table, List.map_flatMap, List.map_map, Function.comp_def,
    instanceList, intMatrix]

theorem intMatrix_eq {n : ℕ} {c : Prices n} (hc : Metric c) (i j : Fin n) :
    (intMatrix c i j : ℚ) = (multiplier (table c) : ℚ) * c s(i,j) := by
  apply clearEntry_spec (hc.nonneg _)
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr
    ⟨j, List.mem_finRange _, rfl⟩⟩

theorem intMatrix_metric {n : ℕ} {c : Prices n} (hc : Metric c) :
    IsMetric (intMatrix c) := by
  constructor
  · intro i j
    unfold intMatrix
    rw [Sym2.eq_swap]
  · intro i j k
    have h := mul_le_mul_of_nonneg_left (hc.triangle i j k)
      (Nat.cast_nonneg (α := ℚ) (multiplier (table c)))
    rw [mul_add, ← intMatrix_eq hc, ← intMatrix_eq hc, ← intMatrix_eq hc] at h
    exact_mod_cast h

theorem symCost_scaled {n : ℕ} {c : Prices n} (hc : Metric c) (e : Sym2 (Fin n)) :
    symCost (intMatrix c) e = (multiplier (table c) : ℝ) * realCost c e := by
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst j
      simp [realCost, hc.diag]
    rw [symCost_mk (intMatrix_metric hc).1 hij, realCost]
    have h := congrArg (fun q : ℚ => (q : ℝ)) (intMatrix_eq hc i j)
    simpa only [Rat.cast_natCast, Rat.cast_mul] using h

theorem lpCost_scaled {n : ℕ} {c : Prices n} (hc : Metric c) (x : Sym2 (Fin n) → ℝ) :
    lpCost (symCost (intMatrix c)) x =
    (multiplier (table c) : ℝ) * lpCost (realCost c) x := by
  unfold lpCost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [symCost_scaled hc, mul_left_comm]

theorem tourCost_scaled {n : ℕ} (hn : 3 ≤ n) {c : Prices n} (hc : Metric c)
    {t : List ℕ} (ht : IsTour n t) :
    (tourCost (intMatrix c) t : ℝ) = (multiplier (table c) : ℝ) * cycleCost c ht := by
  rw [← sum_symCost_cycleEdges_tourEquiv hn (intMatrix_metric hc).1 ht, cycleCost,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => symCost_scaled hc e

/-- The rational bound obtained immediately before the last decimal comparison. -/
noncomputable def margin : ℝ := 3 / 2 - 4350669 / 43317200000

noncomputable def target : ℝ := 1499899562692 / 1000000000000

theorem margin_pos : 0 < margin := by norm_num [margin]

theorem margin_lt_target : margin < target := by norm_num [margin, target]

def Bound (cost lp : ℝ) : Prop :=
  cost ≤ target * lp ∧ (0 < lp → cost < target * lp)

theorem to_target {z b : ℝ} (hb : 0 ≤ b) (h : z ≤ margin * b) : Bound z b :=
  ⟨h.trans (mul_le_mul_of_nonneg_right margin_lt_target.le hb),
    fun hp => h.trans_lt (mul_lt_mul_of_pos_right margin_lt_target hp)⟩

theorem unscale {n : ℕ} (hn : 3 ≤ n) {c : Prices n} (hc : Metric c)
    {t : List ℕ} (ht : IsTour n t) {x : Sym2 (Fin n) → ℝ} (hx : IsHeldKarpFeasible x)
    (h : (tourCost (intMatrix c) t : ℝ) ≤ margin * lpCost (symCost (intMatrix c)) x) :
    Bound (cycleCost c ht) (lpCost (realCost c) x) := by
  have hp : (0 : ℝ) < multiplier (table c) := Nat.cast_pos.mpr (multiplier_pos _)
  have hb : 0 ≤ lpCost (realCost c) x := by
    refine Finset.sum_nonneg fun e _ => mul_nonneg (hx.2.2.1 e) ?_
    exact Rat.cast_nonneg.mpr (hc.nonneg e)
  rw [tourCost_scaled hn hc ht, lpCost_scaled hc, mul_left_comm margin] at h
  exact to_target hb (le_of_mul_le_mul_left h hp)

end Reservations
