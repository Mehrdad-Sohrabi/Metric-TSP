import RecursiveTSP.Threshold
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Choosing a geometric price grid

The sum runs over all integer powers, including infinitely many thresholds
below the first positive edge cost. Nonnegative integration is used to
exchange the infinite sum with the integral before selecting the shift.
-/

noncomputable section

namespace RecursiveTSP.Price

open MeasureTheory Set TSPGap
open scoped ENNReal

private theorem scaled_integrable {g : ℝ → ℝ} (hg : Integrable g)
    {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    IntegrableOn (fun u => b * g (b * u)) (Ioc 1 a) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
  have hh : IntervalIntegrable g volume b (b * a) := hg.intervalIntegrable
  have h := hh.comp_mul_left (c := b)
  rw [div_self hb.ne', mul_div_cancel_left₀ _ hb.ne'] at h
  exact h.const_mul b

private theorem scaled_lintegral {g : ℝ → ℝ} (hg : Integrable g) (hn : ∀ s, 0 ≤ g s)
    {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    (∫⁻ u in Ioc 1 a, ENNReal.ofReal (b * g (b * u))) =
      ∫⁻ s in Ioc b (b*a), ENNReal.ofReal (g s) := by
  have h₁ : 0 ≤ᵐ[volume.restrict (Ioc 1 a)] (fun u => b * g (b * u)) :=
    Filter.Eventually.of_forall (fun _ => mul_nonneg hb.le (hn _))
  have h₂ : 0 ≤ᵐ[volume.restrict (Ioc b (b*a))] g := Filter.Eventually.of_forall hn
  rw [← ofReal_integral_eq_lintegral_ofReal (scaled_integrable hg ha hb) h₁,
    ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn h₂, integral_const_mul]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 1) (b := a) g b
  rw [smul_eq_mul, mul_one, intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_of_le (le_mul_of_one_le_right hb.le ha.le)] at h
  exact congrArg ENNReal.ofReal h

/-- The total expected charge over the geometric grid. The summand omits
the shift factor `u` to make change of variables exact in each band. -/
theorem grid_integral {a : ℝ} (ha : 1 < a) {g : ℝ → ℝ}
    (hg : Integrable g) (hn : ∀ s, 0 ≤ g s) :
    (∫⁻ u in Ioc 1 a, ∑' i : ℤ, ENNReal.ofReal (a^i * g (a^i * u))) =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (g s) := by
  have ha₀ := zero_lt_one.trans ha
  let s := fun i : ℤ => Ioc (a^i) (a^(i+1))
  have hpair : Pairwise (Function.onFun Disjoint s) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Ioc_disjoint_Ioc_of_le (zpow_le_zpow_right₀ ha.le (show i+1 ≤ j by omega))
    · exact (Ioc_disjoint_Ioc_of_le (zpow_le_zpow_right₀ ha.le (show j+1 ≤ i by omega))).symm
  have hu : (⋃ i : ℤ, s i) = Ioi 0 := by
    ext t
    rw [mem_iUnion, mem_Ioi]
    exact ⟨fun ⟨i, hi⟩ => (zpow_pos ha₀ i).trans hi.1, fun h => exists_mem_Ioc_zpow h ha⟩
  rw [← hu, lintegral_iUnion (fun _ => measurableSet_Ioc) hpair]
  rw [lintegral_tsum]
  · refine tsum_congr (fun i => ?_)
    rw [zpow_add₀ ha₀.ne', zpow_one]
    exact scaled_lintegral hg hn ha (zpow_pos ha₀ i)
  · exact fun i =>
      (scaled_integrable hg ha (zpow_pos ha₀ i)).aemeasurable.ennreal_ofReal

/-- A good grid for every nonnegative integrable function on the real
line. The shift can be chosen strictly inside the fundamental interval. -/
theorem good_shift {a : ℝ} (ha : 1 < a) {g : ℝ → ℝ}
    (hg : Integrable g) (hn : ∀ s, 0 ≤ g s) :
    ∃ u ∈ Ioo 1 a, Summable (fun i : ℤ => (a^i * u) * g (a^i * u)) ∧
      (a-1) * (∑' i : ℤ, (a^i * u) * g (a^i * u)) ≤ a * ∫ s in Ioi 0, g s := by
  have ha₀ := zero_lt_one.trans ha
  let f := fun u : ℝ => ∑' i : ℤ, ENNReal.ofReal (a^i * g (a^i * u))
  have hf : AEMeasurable f (volume.restrict (Ioo 1 a)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact AEMeasurable.tsum (fun i =>
      (scaled_integrable hg ha (zpow_pos ha₀ i)).aemeasurable.ennreal_ofReal)
  have hm : volume (Ioo 1 a) ≠ 0 := by
    rw [Real.volume_Ioo, ENNReal.ofReal_ne_zero_iff]
    exact sub_pos.mpr ha
  obtain ⟨u, hu, h⟩ := exists_le_setLAverage hm (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) hf
  let B := ∫ s in Ioi 0, g s
  have hB : 0 ≤ B := integral_nonneg hn
  have hu' : 0 < u := zero_lt_one.trans hu.1
  have hfn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := Filter.Eventually.of_forall hn
  rw [setLAverage_eq, Real.volume_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  unfold f at h
  rw [grid_integral ha hg hn, ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn hfn,
    ← ENNReal.ofReal_div_of_pos (sub_pos.mpr ha)] at h
  have bound : ∀ I : Finset ℤ, (∑ i ∈ I, a^i * g (a^i * u)) ≤ B / (a-1) := by
    intro I
    apply (ENNReal.ofReal_le_ofReal_iff (div_nonneg hB (sub_pos.mpr ha).le)).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (zpow_pos ha₀ i).le (hn _))]
    exact (sum_le_tsum I).trans h
  have hnn : 0 ≤ (fun i : ℤ => (a^i * u) * g (a^i * u)) :=
    fun i => mul_nonneg (mul_pos (zpow_pos ha₀ i) hu').le (hn _)
  have bound' : ∀ I : Finset ℤ, (∑ i ∈ I, (a^i * u)*g (a^i * u)) ≤ (a*B)/(a-1) := by
    intro I
    calc
      _ = u * ∑ i ∈ I, a^i * g (a^i * u) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ a * (B / (a-1)) := mul_le_mul hu.2.le (bound I)
        (Finset.sum_nonneg (fun i _ => mul_nonneg (zpow_pos ha₀ i).le (hn _))) ha₀.le
      _ = _ := (mul_div_assoc a B (a-1)).symm
  refine ⟨u, hu, summable_of_sum_le hnn bound', ?_⟩
  rw [mul_comm (a-1)]
  exact (le_div_iff₀ (sub_pos.mpr ha)).mp (Real.tsum_le_of_sum_le hnn bound')

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ}

private def layer (c : Sym2 (Fin n) → ℝ) (E : Finset (Sym2 (Fin n)))
    (y : Sym2 (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∑ e ∈ E, (Ioc 0 (c e)).indicator (fun _ => y e) t

private theorem layer_int (c : Sym2 (Fin n) → ℝ) (E : Finset (Sym2 (Fin n)))
    (y : Sym2 (Fin n) → ℝ) : Integrable (layer c E y) := by
  apply integrable_finsetSum
  intro e _
  exact (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    ).integrable_indicator measurableSet_Ioc

private theorem layer_integral (hc : ∀ e, 0 ≤ c e) (E : Finset (Sym2 (Fin n)))
    (y : Sym2 (Fin n) → ℝ) :
    (∫ t, layer c E y t) = ∑ e ∈ E, c e * y e := by
  unfold layer
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc, sub_zero,
      max_eq_left (hc e), smul_eq_mul]
  · intro e _
    exact (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      ).integrable_indicator measurableSet_Ioc

private theorem layer_value (c : Sym2 (Fin n) → ℝ) (E : Finset (Sym2 (Fin n)))
    (y : Sym2 (Fin n) → ℝ) (t : ℝ) :
    layer c E y t =
      if 0 < t then ∑ e ∈ E.filter (fun e => t ≤ c e), y e else 0 := by
  by_cases h : 0 < t
  · rw [ite_eq_left h, Finset.sum_filter]
    unfold layer
    exact Finset.sum_congr rfl (fun e _ => by simp [Set.indicator, h])
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero (fun e _ => by simp [Set.indicator, h])

/-- A second proof of the layer formula using the Lebesgue integral.
It gives the integrability needed to average over *continuous* shifts. -/
theorem integral_defect {T : Finset (Sym2 (Fin n))} (hn : 1 ≤ n) (hT : IsKruskal (-c) T)
    (hc : ∀ e, 0 ≤ c e) (x : Sym2 (Fin n) → ℝ) :
    IntegrableOn (defect c x) (Ioi 0) ∧
      (∫ s in Ioi 0, defect c x s) = lpCost c x - ∑ e ∈ T, c e := by
  have hid : (Ioi (0 : ℝ)).indicator (defect c x) =
      fun t => layer c (edgeFinset n) x t - layer c T (fun _ => 1) t := by
    ext t
    rw [layer_value, layer_value]
    by_cases h : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr h), ite_eq_left h, ite_eq_left h, Finset.sum_const,
        nsmul_eq_mul, mul_one, high_rank hn hT]
      rfl
    · rw [indicator_of_notMem (mt mem_Ioi.mp h), ite_eq_right h, ite_eq_right h, sub_zero]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi, hid]
    exact (layer_int _ _ _).sub (layer_int _ _ _)
  · rw [← integral_indicator measurableSet_Ioi, hid,
      integral_sub (layer_int _ _ _) (layer_int _ _ _), layer_integral hc, layer_integral hc]
    simp only [lpCost, mul_one]

/-- The ordinary-shift variant of (5). This gives a single shift controlling every threshold on
the grid. No truncation of the low-price tail is needed. -/
theorem exists_grid {T : Finset (Sym2 (Fin n))} (hn : 1 ≤ n) (hT : IsKruskal (-c) T)
    (hc : ∀ e, 0 ≤ c e) (hx : x ∈ subtourLP n) :
    ∃ u ∈ Ioo (1 : ℝ) 1.0046,
      Summable (fun i : ℤ => (1.0046^i * u) * defect c x (1.0046^i * u)) ∧
      0.0046 * (∑' i : ℤ, (1.0046^i * u) * defect c x (1.0046^i * u)) ≤
        1.0046 * (lpCost c x - ∑ e ∈ T, c e) := by
  obtain ⟨hi, he⟩ := integral_defect hn hT hc x
  let g := (Ioi (0 : ℝ)).indicator (defect c x)
  have hg : Integrable g := hi.integrable_indicator measurableSet_Ioi
  have hgn : ∀ s, 0 ≤ g s := by
    intro s
    exact Set.indicator_nonneg (fun t _ => defect_nonneg hx ⟨0, hn⟩ c t) _
  obtain ⟨u, hu, hs, h⟩ := good_shift (by norm_num : (1 : ℝ) < 1.0046) hg hgn
  have he' : (∫ s in Ioi 0, g s) = lpCost c x - ∑ e ∈ T, c e := by
    unfold g
    rw [setIntegral_indicator measurableSet_Ioi, inter_self, he]
  rw [he', show (1.0046 : ℝ) - 1 = 0.0046 by norm_num] at h
  have hval : ∀ i : ℤ, g (1.0046^i * u) = defect c x (1.0046^i * u) := by
    intro i
    have hu' := zero_lt_one.trans hu.1
    exact indicator_of_mem (mem_Ioi.mpr (by positivity)) _
  simp_rw [hval] at hs h
  exact ⟨u, hu, hs, h⟩

end RecursiveTSP.Price
