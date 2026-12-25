import Reservations.SpokeWindowBudget
import Reservations.PairTransform

/-!
# The actual grid widths in the spoke comparison

In the interior of a premium window, shifting a cost up to its adjusted
band minimum leaves the threshold cuts unchanged. The upper cutoff
0.07204 keeps every such window strictly within its original band.
-/
noncomputable section
namespace Reservations.Spokes.Windows
open Finset TSPGap RecursiveTSP.Price MeasureTheory
set_option maxHeartbeats 1200000

variable {n : ℕ} {x c : Vec n} {T : Finset (Sym2 (Fin n))} (d : Bands c x)

def floorPrice (i : ℤ) := (1+(Column.u:ℝ))*d.s i

def clipped (e : Label n) := d.adjusted (c e)

theorem floor_ge (i : ℤ) : d.s i ≤ floorPrice d i :=
  le_mul_of_one_le_left (d.positive i).le (by linarith [Bands.u_pos])

theorem floor_pos (i : ℤ) : 0 < floorPrice d i :=
  (d.positive _).trans_le (floor_ge d i)

theorem inside_band (i : ℤ) {h : ℝ} (hh : h ≤ 0.07204) :
    floorPrice d i * (1+h) < d.s (i+1) := by
  have bound : (1+(Column.u:ℝ)) * (1+h) < 1.07248769684326 := by
    have ht : (1+(Column.u:ℝ)) * (1+h) ≤ (1+(Column.u:ℝ)) * (1+0.07204) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [Bands.u_pos])
    exact ht.trans_lt (by norm_num [Column.u])
  rw [d.succ, floorPrice, mul_right_comm]
  exact mul_lt_mul_of_pos_right bound (d.positive _)

theorem threshold_clipped (hc : IsMetric c) {i : ℤ} {a : ℝ}
    (hl : floorPrice d i < a) (hu : a ≤ d.s (i+1)) (e : Label n) :
    a ≤ clipped d e ↔ a ≤ c e := by
  refine ⟨fun he => ?_,fun he => he.trans (d.adjusted_ge _)⟩
  by_contra! h
  have hb : d.base (c e) ≤ d.s i := by
    rcases (hc.nonneg e).eq_or_lt with hz|hp
    · rw [← hz,d.base_zero]
      exact (d.positive _).le
    obtain ⟨j, hj, le, -⟩ := d.base_spec hp
    have lt := d.strict_price.lt_iff_lt.mp (le.trans_lt (h.trans_le hu))
    rw [hj]
    exact d.monotone (by omega)
  have hu' : 0 ≤ 1+(Column.u:ℝ) := by linarith [Bands.u_pos]
  exact he.not_gt (max_lt h ((mul_le_mul_of_nonneg_left hb hu').trans_lt hl))

theorem threshold_same {p q : Vec n} {a b : ℝ}
    (h : ∀ e, a ≤ p e ↔ b ≤ q e) : defect p x a = defect q x b := by
  have low' : low p a = low q b := by
    ext e
    simp only [low, mem_filter, ← not_le, h e]
  have high' : levelSet p a = levelSet q b := by
    ext e
    simp only [mem_levelSet, h e]
  rw [defect,defect,low',high']

theorem window_same (hc : IsMetric c) (i : ℤ) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204) :
    (∫ t in (0:ℝ)..h, defect (premium (clipped d) (floorPrice d i)) x t) =
      ∫ t in (0:ℝ)..h, defect (premium c (floorPrice d i)) x t := by
  apply intervalIntegral.integral_congr_Ioo_of_le hh.1.le
  intro t ht
  have h1 := floor_pos d i
  rw [defect_premium h1 ht.1,defect_premium h1 ht.1]
  apply threshold_same
  apply threshold_clipped d hc (i := i)
  · exact lt_add_of_pos_right _ (mul_pos h1 ht.1)
  · rw [← mul_one (floorPrice d i)] -- use the band inequality after factoring
    simpa only [mul_one,mul_add] using (inside_band d i (ht.2.le.trans hh.2)).le

/-- The scaled windows of Section 11, over all distinct selected levels, fit
inside a single LP-minus-tree gap, even with the actual adjusted costs. -/
theorem sum_adjusted_windows (hx : x ∈ subtourLP n) (r : Fin n)
    (hc : IsMetric c) (hT : IsKruskal (-c) T)
    (S : Finset ℤ) (h : ℤ → ℝ) (hh : ∀ i ∈ S, h i ∈ Set.Ioc 0 0.07204) :
    (∑ i ∈ S, floorPrice d i *
      ∫ t in (0:ℝ)..h i, defect (premium (clipped d) (floorPrice d i)) x t)
      ≤ lpCost c x - ∑ e ∈ T, c e := by
  have bound (i j : ℤ) (hi : i ∈ S) (lt : i < j) : floorPrice d i*(1+h i) ≤ floorPrice d j :=
    ((inside_band d i (hh i hi).2).le.trans (d.monotone (by omega))).trans (floor_ge d j)
  have same : ∀ i ∈ S, floorPrice d i *
      (∫ t in (0:ℝ)..h i, defect (premium (clipped d) (floorPrice d i)) x t) =
      floorPrice d i * (∫ t in (0:ℝ)..h i, defect (premium c (floorPrice d i)) x t) :=
    fun i hi => congrArg _ (window_same d hc i (hh i hi))
  rw [sum_congr rfl same]
  apply sum_windows_le_gap hx r hc.nonneg hT S (floorPrice d) h
    (fun i _ => floor_pos d i) (fun i hi => (hh i hi).1)
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with hij|hji
  · exact .inl (bound i j hi hij)
  · exact .inr (bound j i hj hji)

end Reservations.Spokes.Windows
