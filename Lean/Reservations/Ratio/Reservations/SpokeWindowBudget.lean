import RecursiveTSP.Threshold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Disjoint premium windows fit in the full Kruskal defect

Section 11 charges an allowance to a price window inside each grid interval.
This module bounds the sum over all nonoverlapping windows by the total
LP-minus-MST gap. The proof allows the premium to be clipped to zero:
the change of variables then holds on the open interval of integration,
avoiding any convention about the mass at zero.
-/
noncomputable section
namespace Reservations.Spokes.Windows
open Finset TSPGap RecursiveTSP.Price MeasureTheory
set_option maxHeartbeats 1200000

variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ} {T : Finset (Sym2 (Fin n))}

/-- Contribution of one price to the threshold integral. -/
def step (a w t : ℝ) := Set.indicator {s : ℝ | s ≤ a} (fun _ => w) t

theorem step_eq (a w t : ℝ) : step a w t = if t ≤ a then w else 0 := by
  by_cases ht : t ≤ a <;> simp [step,ht]

theorem integrable_step (a w b d : ℝ) : IntervalIntegrable (step a w) volume b d := by
  refine (intervalIntegrable_const (c := w)).mono_fun ?_ ?_
  · exact (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
  · filter_upwards with t
    by_cases ht : t ≤ a <;> simp [step_eq, ht]

theorem integral_step {a M : ℝ} (ha : a ∈ Set.Icc 0 M) (w : ℝ) :
    (∫ t in (0:ℝ)..M, step a w t) = a * w := by
  unfold step
  rw [intervalIntegral.integral_indicator ha]
  simp

theorem sum_step_integrable (S : Finset (Sym2 (Fin n)))
    (c w : Sym2 (Fin n) → ℝ) (b d : ℝ) :
    IntervalIntegrable (fun t => ∑ e ∈ S, step (c e) (w e) t) volume b d := by
  have h := IntervalIntegrable.sum S (f := fun e => step (c e) (w e))
    (fun e _ => integrable_step _ _ b d)
  convert h using 1
  ext t
  simp [Finset.sum_apply]

theorem integral_sum_step (S : Finset (Sym2 (Fin n)))
    (c w : Sym2 (Fin n) → ℝ) {M : ℝ} (hc : ∀ e ∈ S, c e ∈ Set.Icc 0 M) :
    (∫ t in (0:ℝ)..M, ∑ e ∈ S, step (c e) (w e) t) = ∑ e ∈ S, c e * w e := by
  rw [intervalIntegral.integral_finsetSum (f := fun e => step (c e) (w e))
    (fun e _ => integrable_step _ _ _ _)]
  exact sum_congr rfl (fun e he => integral_step (hc e he) _)

theorem defect_steps (hn : 1 ≤ n) (hT : IsKruskal (-c) T) (x : Sym2 (Fin n) → ℝ) :
    defect c x = fun t =>
      (∑ e ∈ edgeFinset n, step (c e) (x e) t) - ∑ e ∈ T, step (c e) 1 t := by
  funext t
  rw [defect, ← high_rank hn hT t, levelSet, sum_filter]
  simp only [step_eq, sum_boole]

theorem integrable_defect (hn : 1 ≤ n) (hT : IsKruskal (-c) T) (x : Sym2 (Fin n) → ℝ)
    (a b : ℝ) : IntervalIntegrable (defect c x) volume a b := by
  rw [defect_steps hn hT x]
  exact (sum_step_integrable _ c x a b).sub (sum_step_integrable T c (fun _ => 1) a b)

theorem integral_defect (hn : 1 ≤ n) (hT : IsKruskal (-c) T) (x : Sym2 (Fin n) → ℝ)
    {M : ℝ} (hc : ∀ e ∈ edgeFinset n, c e ∈ Set.Icc 0 M) :
    (∫ t in (0:ℝ)..M, defect c x t) = lpCost c x - ∑ e ∈ T, c e := by
  rw [defect_steps hn hT x,
    intervalIntegral.integral_sub (sum_step_integrable _ c x 0 M)
      (sum_step_integrable T c (fun _ => 1) 0 M),
    integral_sum_step _ _ x hc,
    integral_sum_step T _ (fun _ => 1) (fun e he => hc e (subset_edgeFinset_of_isSpanningTree hT.1 he))]
  simp [lpCost]

/-- The clipped premium at a positive base price `u`. -/
def premium (c : Sym2 (Fin n) → ℝ) (u : ℝ) (e : Sym2 (Fin n)) := max 0 (c e/u - 1)

theorem defect_premium {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    defect (premium c u) x t = defect c x (u + u*t) := by
  have iff (e : Sym2 (Fin n)) : t ≤ premium c u e ↔ u + u*t ≤ c e := by
    rw [premium, le_max_iff, or_iff_right (not_le.mpr ht), le_sub_iff_add_le, le_div_iff₀ hu]
    ring_nf
  have h : low (premium c u) t = low c (u + u*t) := by
    ext e
    simp only [low, mem_filter, ← not_le, iff e]
  rw [defect, defect, h]
  have h' : levelSet (premium c u) t = levelSet c (u + u*t) := by
    ext e
    simp only [mem_levelSet, iff e]
  rw [h']

theorem premium_window {u h : ℝ} (hu : 0 < u) (hh : 0 ≤ h) :
    u * (∫ t in (0:ℝ)..h, defect (premium c u) x t) =
      ∫ t in u..u*(1+h), defect c x t := by
  have heq : Set.EqOn (defect (premium c u) x)
      (fun t => defect c x (u + u*t)) (Set.Ioo 0 h) :=
    fun _ ht => defect_premium hu ht.1
  rw [intervalIntegral.integral_congr_Ioo_of_le hh heq,
    intervalIntegral.integral_comp_add_mul _ hu.ne', smul_eq_mul,
    mul_inv_cancel_left₀ hu.ne', mul_zero, add_zero, mul_add u 1 h, mul_one]

/-- Disjoint intervals may touch at endpoints. The orientation of ties in
the threshold graph therefore has no effect on this inequality. -/
theorem disjoint_integrals {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t) (hfint : ∀ u v, IntervalIntegrable f volume u v)
    {M : ℝ} (hM : 0 ≤ M) (ha : ∀ i ∈ S, 0 ≤ a i) (hab : ∀ i ∈ S, a i < b i)
    (hb : ∀ i ∈ S, b i ≤ M)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    (∑ i ∈ S, ∫ t in a i..b i, f t) ≤ ∫ t in (0:ℝ)..M, f t := by
  classical
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · rw [sum_empty]
      exact intervalIntegral.integral_nonneg_of_forall hM hf
    obtain ⟨i, hi, hmax⟩ := exists_max_image S a hs
    have sep' : ∀ j ∈ S.erase i, b j ≤ a i := by
      intro j hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      rcases sep j hj i hi hne with h|h
      · exact h
      · exact ((hab i hi).not_ge (h.trans (hmax _ hj))).elim
    have rest := ih _ (erase_ssubset hi) (ha _ hi)
      (fun j hj => ha j (mem_of_mem_erase hj))
      (fun j hj => hab j (mem_of_mem_erase hj))
      sep'
      (fun j hj k hk => sep j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
    rw [← add_sum_erase _ _ hi, add_comm]
    apply (add_le_add_left rest _).trans
    rw [intervalIntegral.integral_add_adjacent_intervals (hfint _ _) (hfint _ _)]
    exact intervalIntegral.integral_mono_interval le_rfl ((ha i hi).trans (hab i hi).le)
      (hb _ hi) (Filter.Eventually.of_forall hf) (hfint _ _)

/-- **Global control for all scheduled windows.** Their total allowance
is at most the *single* difference between LP and Kruskal tree costs. -/
theorem sum_windows_le_gap {ι : Type*} (hx : x ∈ subtourLP n) (r : Fin n)
    (hc : ∀ e, 0 ≤ c e) (hT : IsKruskal (-c) T)
    (S : Finset ι) (u h : ι → ℝ) (hu : ∀ i ∈ S, 0 < u i) (hh : ∀ i ∈ S, 0 < h i)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      u i*(1+h i) ≤ u j ∨ u j*(1+h j) ≤ u i) :
    (∑ i ∈ S, u i * ∫ t in (0:ℝ)..h i, defect (premium c (u i)) x t)
      ≤ lpCost c x - ∑ e ∈ T, c e := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt r.isLt)
  let b := fun i => u i * (1+h i)
  let M := (∑ e ∈ edgeFinset n, c e) + ∑ i ∈ S, b i
  have hb : ∀ i ∈ S, 0 ≤ b i := fun i hi =>
    mul_nonneg (hu i hi).le (by linarith [hh i hi])
  have hn1 := sum_nonneg (s := edgeFinset n) (fun e _ => hc e)
  have hn2 := sum_nonneg hb
  have hMc : ∀ e ∈ edgeFinset n, c e ∈ Set.Icc 0 M := fun e he =>
    ⟨hc e, le_add_of_le_of_nonneg (single_le_sum (fun e _ => hc e) he) hn2⟩
  have hMb : ∀ i ∈ S, b i ≤ M := fun i hi =>
    le_add_of_nonneg_of_le hn1 (single_le_sum hb hi)
  have less : ∀ i ∈ S, u i < b i := by
    intro i hi
    dsimp [b]
    nlinarith [mul_pos (hu i hi) (hh i hi)]
  rw [← integral_defect hn hT x hMc]
  refine le_trans ?_ (disjoint_integrals S u b (defect c x) (defect_nonneg hx r _)
    (integrable_defect hn hT x) (add_nonneg hn1 hn2)
    (fun i hi => (hu i hi).le) less hMb sep)
  exact le_of_eq (sum_congr rfl (fun i hi => premium_window (hu i hi) (hh i hi).le))

end Reservations.Spokes.Windows
