import Reservations.Thresholds

/-!
# Fitting a retention table to a piecewise antitone need

The scalar inequality of the purchases asks, at every regular threshold `z`, that a need
`f z` be at most `tab.value z`; the payment side pays `γ·tab.average`. Any table dominating
`f` has `tab.average ≥ ∫₀¹ f` (`Table.integral_le_average`). Conversely, if `f` is bounded
below and antitone between the points of a finite set `B` of breakpoints, then for every
`ε > 0` some table dominates `f` on `(0,1]` and has `tab.average ≤ ∫₀¹ f + ε`
(`Table.exists_fit`).

The table is the step function on the grid `k/N` taking, on `(k/N,(k+1)/N]`, the value of
`f` at the left end, or an upper bound of `f` when a breakpoint lies in the interval. Its
excess over `∫ f` is at most `(hi - lo)(1 + 2|B|)/N`.
-/
noncomputable section
namespace Reservations.Retention
open Finset MeasureTheory
set_option maxHeartbeats 4000000

namespace Table

/-- The grid point `k/N`. -/
def grid (N : ℕ) (k : ℕ) : ℝ := (k:ℝ)/N

theorem grid_mem {N k : ℕ} (hk : k ≤ N) : grid N k ∈ Set.Icc (0:ℝ) 1 := by
  unfold grid
  rcases Nat.eq_zero_or_pos N with rfl|hN
  · simp
  · refine ⟨by positivity,?_⟩
    rw [div_le_one (by exact_mod_cast hN)]
    exact_mod_cast hk

theorem grid_le_succ (N k : ℕ) : grid N k ≤ grid N (k+1) := by
  unfold grid
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)

theorem grid_diff {N : ℕ} (hN : 0 < N) (k : ℕ) : grid N (k+1) - grid N k = 1 / N := by
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold grid
  push_cast
  field_simp
  ring

/-- The step table equal to `v k` on `(k/N,(k+1)/N]` for `k < N`. -/
def steps (N : ℕ) (v : ℕ → ℝ) : Table where
  cuts := (Finset.range (N+1)).image (grid N)
  bounded q hq := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hq
    exact grid_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  finalValue := 0
  charge q := ∑ k ∈ Finset.range N,
    v k * ((if q = grid N (k+1) then 1 else 0) - (if q = grid N k then 1 else 0))

theorem steps_sum (N : ℕ) (v : ℕ → ℝ) (φ : ℝ → ℝ) :
    ∑ q ∈ (steps N v).cuts, φ q * (steps N v).charge q =
      ∑ k ∈ Finset.range N, v k * (φ (grid N (k+1)) - φ (grid N k)) := by
  change ∑ q ∈ (Finset.range (N+1)).image (grid N), φ q * (∑ k ∈ Finset.range N,
    v k * ((if q = grid N (k+1) then 1 else 0) - (if q = grid N k then 1 else 0))) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have h1 : grid N (k+1) ∈ (Finset.range (N+1)).image (grid N) :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have h0 : grid N k ∈ (Finset.range (N+1)).image (grid N) :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have e : ∀ q, φ q * (v k * ((if q = grid N (k+1) then 1 else 0) - (if q = grid N k then 1 else 0))) =
      v k * ((if q = grid N (k+1) then φ q else 0) - (if q = grid N k then φ q else 0)) := by
    intro q
    split_ifs <;> ring
  simp only [e]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',
    ite_eq_left h1,ite_eq_left h0]

theorem steps_value (N : ℕ) (v : ℕ → ℝ) (z : ℝ) :
    (steps N v).value z = ∑ k ∈ Finset.range N,
      v k * ((if z ≤ grid N (k+1) then 1 else 0) - (if z ≤ grid N k then 1 else 0)) := by
  have h := steps_sum N v (fun q => if z ≤ q then 1 else 0)
  unfold Table.value Table.part
  rw [show (steps N v).finalValue = 0 from rfl,zero_add,← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Set.indicator_apply]
  simp only [Set.mem_Iic]
  split_ifs <;> simp

theorem steps_average (N : ℕ) (v : ℕ → ℝ) :
    (steps N v).average = ∑ k ∈ Finset.range N, v k * (grid N (k+1) - grid N k) := by
  unfold Table.average
  rw [show (steps N v).finalValue = 0 from rfl,zero_add]
  exact steps_sum N v id

/-- An upper bound of a piecewise antitone function: its maximum over `0` and the breakpoints. -/
theorem le_piece_start (f : ℝ → ℝ) (B : Finset ℝ)
    (hanti : ∀ z w, 0 ≤ z → z ≤ w → w ≤ 1 → (∀ b ∈ B, ¬ (z < b ∧ b ≤ w)) → f w ≤ f z)
    {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    f z ≤ (insert (0:ℝ) B).sup' (Finset.insert_nonempty _ _) f := by
  have hne : ((insert (0:ℝ) B).filter fun p => p ≤ z).Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hz.1⟩⟩
  have hpmem := ((insert (0:ℝ) B).filter fun p => p ≤ z).max'_mem hne
  obtain ⟨hpP,hpz⟩ := Finset.mem_filter.mp hpmem
  have hp0 : 0 ≤ ((insert (0:ℝ) B).filter fun p => p ≤ z).max' hne :=
    ((insert (0:ℝ) B).filter fun p => p ≤ z).le_max' 0
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hz.1⟩)
  have hfree : ∀ b ∈ B, ¬ (((insert (0:ℝ) B).filter fun p => p ≤ z).max' hne < b ∧ b ≤ z) := by
    rintro b hb ⟨h1,h2⟩
    have := ((insert (0:ℝ) B).filter fun p => p ≤ z).le_max' b
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hb,h2⟩)
    linarith
  exact (hanti _ z hp0 hpz hz.2 hfree).trans (Finset.le_sup' f hpP)

/-- **Fitting a table under a majorant.** A function bounded below on `[0,1]` and antitone
between the points of a finite set `B` (no point of `B` in `(z,w]` gives `f w ≤ f z`) is
dominated on `(0,1]` by a retention table whose average exceeds `∫₀¹ g` by at most `ε`, for any
integrable `g ≥ f` on `(0,1)`. The function `f` itself need not be known to be integrable. -/
theorem exists_fit_le (f : ℝ → ℝ) (B : Finset ℝ) (lo : ℝ)
    (hlo : ∀ z ∈ Set.Icc (0:ℝ) 1, lo ≤ f z)
    (hanti : ∀ z w, 0 ≤ z → z ≤ w → w ≤ 1 → (∀ b ∈ B, ¬ (z < b ∧ b ≤ w)) → f w ≤ f z)
    (g : ℝ → ℝ) (hint : IntervalIntegrable g volume 0 1)
    (hfg : ∀ z ∈ Set.Ioo (0:ℝ) 1, f z ≤ g z) {ε : ℝ} (hε : 0 < ε) :
    ∃ tab : Table, (∀ z ∈ Set.Ioc (0:ℝ) 1, f z ≤ tab.value z) ∧
      tab.average ≤ (∫ z in (0:ℝ)..1, g z) + ε := by
  set hi := (insert (0:ℝ) B).sup' (Finset.insert_nonempty _ _) f with hhi
  have hup : ∀ z ∈ Set.Icc (0:ℝ) 1, f z ≤ hi := fun z hz => le_piece_start f B hanti hz
  have hlohi : lo ≤ hi := (hlo 0 ⟨le_rfl,zero_le_one⟩).trans (hup 0 ⟨le_rfl,zero_le_one⟩)
  set K := (hi - lo) * (1 + 2 * (B.card:ℝ)) with hK
  have hK0 : 0 ≤ K := mul_nonneg (by linarith) (by positivity)
  obtain ⟨N,hN⟩ : ∃ N : ℕ, K / ε < N := exists_nat_gt (K / ε)
  have hNr : (0:ℝ) < N := lt_of_le_of_lt (div_nonneg hK0 hε.le) hN
  have hNpos : 0 < N := by exact_mod_cast hNr
  set bad : ℕ → Prop := fun k => ∃ b ∈ B, grid N k < b ∧ b ≤ grid N (k+1) with hbad
  set v : ℕ → ℝ := fun k => if bad k then hi else f (grid N k) with hv
  -- the interval of the grid containing a point
  have locate : ∀ j : ℕ, ∀ z : ℝ, grid N j < z → z ≤ grid N (j+1) → ⌈z * N⌉₊ = j + 1 := by
    intro j z h1 h2
    unfold grid at h1 h2
    rw [div_lt_iff₀ hNr] at h1
    rw [le_div_iff₀ hNr] at h2
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor
    · simpa using h1
    · exact_mod_cast h2
  refine ⟨steps N v,?_,?_⟩
  · -- domination
    intro z hz
    obtain ⟨hz0,hz1⟩ := hz
    have hc1 : 1 ≤ ⌈z * N⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hz0 hNr)).ne'
    have hcN : ⌈z * N⌉₊ ≤ N := Nat.ceil_le.mpr (by nlinarith)
    set k := ⌈z * N⌉₊ - 1 with hk
    have hkN : k < N := by omega
    have hk1 : k + 1 = ⌈z * N⌉₊ := by omega
    have hcast : (k:ℝ) = (⌈z * N⌉₊ : ℝ) - 1 := by
      rw [hk,Nat.cast_sub hc1]
      simp
    have hlt : grid N k < z := by
      unfold grid
      rw [div_lt_iff₀ hNr,hcast]
      have := Nat.ceil_lt_add_one (mul_nonneg hz0.le hNr.le)
      linarith
    have hle : z ≤ grid N (k+1) := by
      unfold grid
      rw [le_div_iff₀ hNr,hk1]
      exact Nat.le_ceil _
    have hval : (steps N v).value z = v k := by
      rw [steps_value,Finset.sum_eq_single k]
      · rw [ite_eq_left hle,ite_eq_right (not_le.mpr hlt)]
        ring
      · intro j _ hjk
        by_cases h1 : z ≤ grid N j
        · rw [ite_eq_left (h1.trans (grid_le_succ N j)),ite_eq_left h1]
          ring
        · by_cases h2 : z ≤ grid N (j+1)
          · exfalso
            have := locate j z (not_le.mp h1) h2
            omega
          · rw [ite_eq_right h2,ite_eq_right h1]
            ring
      · intro h
        exact absurd (Finset.mem_range.mpr hkN) h
    rw [hval]
    by_cases hb : bad k
    · simp only [hv,ite_eq_left hb]
      exact hup z ⟨hz0.le,hz1⟩
    · simp only [hv,ite_eq_right hb]
      apply hanti (grid N k) z (grid_mem hkN.le).1 hlt.le hz1
      rintro b hbB ⟨h1,h2⟩
      exact hb ⟨b,hbB,h1,h2.trans hle⟩
  · -- the average
    have hsub : ∀ k < N, IntervalIntegrable g volume (grid N k) (grid N (k+1)) := by
      intro k hk
      refine hint.mono_set ?_
      rw [Set.uIcc_of_le (grid_le_succ N k),Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc (grid_mem hk.le).1 (grid_mem (show k+1 ≤ N by omega)).2
    have hsplit : (∫ z in (0:ℝ)..1, g z) =
        ∑ k ∈ Finset.range N, ∫ z in (grid N k)..(grid N (k+1)), g z := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g)
        (a := grid N) (n := N) hsub
      have h0 : grid N 0 = 0 := by simp [grid]
      have h1 : grid N N = 1 := by
        unfold grid
        field_simp
      rw [h0,h1] at h
      exact h.symm
    set w : ℕ → ℝ := fun k => if bad k then lo else f (grid N (k+1)) with hw
    have hlow : ∀ k ∈ Finset.range N,
        (1 / (N:ℝ)) * w k ≤ ∫ z in (grid N k)..(grid N (k+1)), g z := by
      intro k hk
      have hkN := Finset.mem_range.mp hk
      have hconst : (∫ _ in (grid N k)..(grid N (k+1)), w k) = (1 / (N:ℝ)) * w k := by
        rw [intervalIntegral.integral_const,smul_eq_mul,grid_diff hNpos]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on_of_le_Ioo (grid_le_succ N k)
        intervalIntegrable_const (hsub k hkN) ?_
      intro z hz
      have hz01 : z ∈ Set.Ioo (0:ℝ) 1 := ⟨(grid_mem hkN.le).1.trans_lt hz.1,
        hz.2.trans_le (grid_mem (show k+1 ≤ N by omega)).2⟩
      refine le_trans ?_ (hfg z hz01)
      by_cases hb : bad k
      · simp only [hw,ite_eq_left hb]
        exact hlo z ⟨hz01.1.le,hz01.2.le⟩
      · simp only [hw,ite_eq_right hb]
        apply hanti z (grid N (k+1)) ((grid_mem hkN.le).1.trans hz.1.le) hz.2.le
          (grid_mem (show k+1 ≤ N by omega)).2
        rintro b hbB ⟨h1,h2⟩
        exact hb ⟨b,hbB,hz.1.trans h1,h2⟩
    have hint_lb : (1 / (N:ℝ)) * ∑ k ∈ Finset.range N, w k ≤ ∫ z in (0:ℝ)..1, g z := by
      rw [hsplit,Finset.mul_sum]
      exact Finset.sum_le_sum hlow
    have havg : (steps N v).average = (1 / (N:ℝ)) * ∑ k ∈ Finset.range N, v k := by
      rw [steps_average,Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [grid_diff hNpos]
      ring
    -- the excess, term by term
    have hterm : ∀ k ∈ Finset.range N, v k - w k ≤
        (f (grid N k) - f (grid N (k+1))) + (if bad k then 2 * (hi - lo) else 0) := by
      intro k hk
      have hkN := Finset.mem_range.mp hk
      by_cases hb : bad k
      · simp only [hv,hw,ite_eq_left hb]
        have a1 := hlo _ (grid_mem hkN.le)
        have a2 := hup _ (grid_mem (show k+1 ≤ N by omega))
        linarith
      · simp only [hv,hw,ite_eq_right hb]
        linarith
    have htel : ∑ k ∈ Finset.range N, (f (grid N k) - f (grid N (k+1))) = f 0 - f 1 := by
      rw [Finset.sum_range_sub' (fun k => f (grid N k))]
      have h0 : grid N 0 = 0 := by simp [grid]
      have h1 : grid N N = 1 := by
        unfold grid
        field_simp
      simp only [h0,h1]
    have hcard : ((Finset.range N).filter bad).card ≤ B.card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := B) (f := fun b => ⌈b * N⌉₊ - 1))
      intro k hk
      obtain ⟨hk',b,hb,h1,h2⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_image.mpr ⟨b,hb,?_⟩
      have := locate k b h1 h2
      omega
    have hbadsum : ∑ k ∈ Finset.range N, (if bad k then 2 * (hi - lo) else 0) ≤
        2 * (hi - lo) * B.card := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have : (((Finset.range N).filter bad).card : ℝ) ≤ B.card := by exact_mod_cast hcard
      nlinarith
    have hexcess : ∑ k ∈ Finset.range N, (v k - w k) ≤ K := by
      calc ∑ k ∈ Finset.range N, (v k - w k)
          ≤ ∑ k ∈ Finset.range N, ((f (grid N k) - f (grid N (k+1))) +
              (if bad k then 2 * (hi - lo) else 0)) := Finset.sum_le_sum hterm
        _ = (f 0 - f 1) + ∑ k ∈ Finset.range N, (if bad k then 2 * (hi - lo) else 0) := by
          rw [Finset.sum_add_distrib,htel]
        _ ≤ (hi - lo) + 2 * (hi - lo) * B.card := by
          have a1 := hup 0 ⟨le_rfl,zero_le_one⟩
          have a2 := hlo 1 ⟨zero_le_one,le_rfl⟩
          linarith
        _ = K := by
          rw [hK]
          ring
    have hKN : K / N < ε := by
      rw [div_lt_iff₀ hNr]
      rw [div_lt_iff₀ hε] at hN
      linarith
    calc (steps N v).average = (1 / (N:ℝ)) * ∑ k ∈ Finset.range N, v k := havg
      _ = (1 / (N:ℝ)) * ∑ k ∈ Finset.range N, w k +
          (1 / (N:ℝ)) * ∑ k ∈ Finset.range N, (v k - w k) := by
        rw [Finset.sum_sub_distrib]
        ring
      _ ≤ (∫ z in (0:ℝ)..1, g z) + K / N := by
        have : (1 / (N:ℝ)) * ∑ k ∈ Finset.range N, (v k - w k) ≤ K / N := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right hexcess hNr.le
        linarith
      _ ≤ (∫ z in (0:ℝ)..1, g z) + ε := by linarith

/-- **Fitting a table.** A function bounded below on `[0,1]`, antitone between the points of a
finite set `B` and integrable on `[0,1]` is dominated on `(0,1]` by a retention table whose
average exceeds its integral by at most `ε`. -/
theorem exists_fit (f : ℝ → ℝ) (B : Finset ℝ) (lo : ℝ)
    (hlo : ∀ z ∈ Set.Icc (0:ℝ) 1, lo ≤ f z)
    (hanti : ∀ z w, 0 ≤ z → z ≤ w → w ≤ 1 → (∀ b ∈ B, ¬ (z < b ∧ b ≤ w)) → f w ≤ f z)
    (hint : IntervalIntegrable f volume 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ tab : Table, (∀ z ∈ Set.Ioc (0:ℝ) 1, f z ≤ tab.value z) ∧
      tab.average ≤ (∫ z in (0:ℝ)..1, f z) + ε :=
  exists_fit_le f B lo hlo hanti f hint (fun _ _ => le_rfl) hε

end Table

end Reservations.Retention
