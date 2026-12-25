import Reservations.Shift

/-!
# Exact logarithmic averages of the grid step functions

A positive breakpoint b has phase a ∈ [1, μ] if b = a μ^j.
For shift s, the largest grid price at most b, divided by b, is s/a on
the first piece and s/(a μ) on the second. The two integrals fit together
exactly. The expressions below are per unit breakpoint b.
-/
noncomputable section
namespace Reservations.Grid
open Column Set MeasureTheory intervalIntegral
set_option maxHeartbeats 1800000

def phase (m a s : ℝ) : ℝ := if s ≤ a then s/a else s/(a*m)

theorem scaled (F : ℝ → ℝ) {a b c : ℝ} (hc : c ≠ 0) :
    (∫ s in a..b, F (s/c)/s) = ∫ x in a/c..b/c, F x/x := by
  rw [← inv_smul_integral_comp_div (fun x => F x/x) c, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  by_cases hs : s = 0
  · simp [hs]
  field_simp

theorem roll {m a : ℝ} (ha : 1 ≤ a) (hb : a ≤ m) {F : ℝ → ℝ} (hf : Continuous F) :
    IntervalIntegrable (fun s => F (phase m a s)/s) volume 1 m ∧
    (∫ s in (1:ℝ)..m, F (phase m a s)/s) = ∫ x in (1/m)..1, F x/x := by
  have ap : 0 < a := by linarith
  have mp : 0 < m := by linarith
  have L : EqOn (fun s => F (phase m a s)/s) (fun s => F (s/a)/s) (uIoo 1 a) := by
    rw [uIoo_of_le ha]
    exact fun s hs => by simp only [phase, ite_eq_left hs.2.le]
  have R : EqOn (fun s => F (phase m a s)/s) (fun s => F (s/(a*m))/s) (uIoo a m) := by
    rw [uIoo_of_le hb]
    exact fun s hs => by simp only [phase, ite_eq_right (not_le_of_gt hs.1)]
  have int {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) {f : ℝ → ℝ} (h : Continuous f) :
      IntervalIntegrable (fun x => f x/x) volume u v :=
    ContinuousOn.intervalIntegrable_of_Icc hv (h.continuousOn.div continuousOn_id
      (fun _ h' => (hu.trans_le h'.1).ne'))
  have il := (intervalIntegrable_congr_uIoo L (μ := volume)).mpr
    (int one_pos ha (hf.comp (continuous_id.div_const _)))
  have ir := (intervalIntegrable_congr_uIoo R (μ := volume)).mpr
    (int ap hb (hf.comp (continuous_id.div_const _)))
  refine ⟨il.trans ir, ?_⟩
  rw [← integral_add_adjacent_intervals il ir, integral_congr_uIoo L, integral_congr_uIoo R,
    scaled F ap.ne', scaled F (mul_pos ap mp).ne', div_self ap.ne',
    show a/(a*m) = 1/m by field_simp, show m/(a*m) = 1/a by field_simp, add_comm]
  exact integral_add_adjacent_intervals (int (by positivity) (one_div_le_one_div_of_le ap hb) hf)
    (int (by positivity) ((div_le_one ap).mpr ha) hf)

/-- Normalized sum of the geometric series for a single lower step. -/
def gridStep (m a s : ℝ) := phase m a s / (1-1/m)
/-- Clipping cost for one unit of a positive edge price. -/
def clipping (m a v s : ℝ) := max ((1+v)*phase m a s - 1) 0
/-- Lower whole intervals and the partial last one. -/
def window (m a v s : ℝ) :=
  (m-1-v)*(1/m)*gridStep m a s + max (1-(1+v)*phase m a s) 0

theorem step_mean {m a : ℝ} (hm : 1 < m) (ha : 1 ≤ a) (hb : a ≤ m) :
    IntervalIntegrable (fun s => gridStep m a s/s) volume 1 m ∧
    (∫ s in (1:ℝ)..m, gridStep m a s/s) = 1 := by
  have h := roll ha hb (show Continuous (fun x : ℝ => x/(1-1/m)) by fun_prop)
  have mp := one_pos.trans hm
  have h₁ := (div_lt_one mp).mpr hm
  refine ⟨h.1,h.2.trans ?_⟩
  have e : (∫ x in (1/m)..1, x/(1-1/m)/x) = ∫ _ in (1/m)..1, (1/(1-1/m)) := by
    apply integral_congr_Ioo_of_le h₁.le
    intro x hx
    have x0 : 0 < x := lt_trans (by positivity) hx.1
    field_simp
  rw [e,intervalIntegral.integral_const, smul_eq_mul, mul_one_div, div_self (by linarith : 1-1/m ≠ 0)]

theorem clipping_mean {m a v : ℝ} (hv : 0 < v) (hm : 1+v < m) (ha : 1 ≤ a) (hb : a ≤ m) :
    IntervalIntegrable (fun s => clipping m a v s/s) volume 1 m ∧
    (∫ s in (1:ℝ)..m, clipping m a v s/s) = v-Real.log (1+v) := by
  have hh : 0 < 1+v := by linarith
  have mp := hh.trans hm
  have hp : 0 < 1/m := by positivity
  have hm' : 1/m ≤ 1/(1+v) := one_div_le_one_div_of_le hh hm.le
  have hl : 1/(1+v) ≤ 1 := (div_le_one hh).mpr (by linarith)
  let f := fun x : ℝ => max ((1+v)*x-1) 0
  have cf : Continuous f := by unfold f; fun_prop
  have hh' := roll ha hb cf
  refine ⟨hh'.1,hh'.2.trans ?_⟩
  have hfi {p q : ℝ} (p0 : 0 < p) (pq : p ≤ q) :
      IntervalIntegrable (fun x => f x/x) volume p q :=
    ContinuousOn.intervalIntegrable_of_Icc pq (cf.continuousOn.div continuousOn_id
      (fun _ h => (p0.trans_le h.1).ne'))
  have zero : (∫ x in (1/m)..(1/(1+v)), f x/x) = 0 := by
    rw [integral_congr_Ioo_of_le hm' (g := fun _ => 0)]
    · simp
    intro x hx
    have h : (1+v)*x ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hh).mp hx.2.le
    simp [f, max_eq_right (sub_nonpos.mpr h)]
  have rest : (∫ x in (1/(1+v))..1, f x/x) =
      ∫ x in (1/(1+v))..1, ((1+v)-1/x) := by
    apply integral_congr_Ioo_of_le hl
    intro x hx
    have h : 1 ≤ (1+v)*x := by rw [mul_comm]; exact (div_le_iff₀ hh).mp hx.1.le
    have x0 : 0 < x := (hp.trans_le hm').trans hx.1
    change f x/x = 1+v-1/x
    rw [show f x = (1+v)*x-1 from max_eq_left (sub_nonneg.mpr h)]
    field_simp
  have hi : IntervalIntegrable (fun x => 1/x) volume (1/(1+v)) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hl (continuousOn_const.div continuousOn_id
      fun _ h => ((hp.trans_le hm').trans_le h.1).ne')
  have hn : (0:ℝ) ∉ uIcc (1/(1+v)) 1 := by
    rw [uIcc_of_le hl]
    exact fun h => (hp.trans_le hm').not_ge h.1
  rw [← integral_add_adjacent_intervals (hfi hp hm') (hfi (hp.trans_le hm') hl),
    zero, zero_add, rest, intervalIntegral.integral_sub intervalIntegrable_const hi,
    integral_one_div hn, one_div_one_div, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  field_simp
  ring

theorem window_eq {m : ℝ} (hm : 1 < m) (a v s : ℝ) :
    window m a v s = clipping m a v s + 1 - v*gridStep m a s := by
  have mp := one_pos.trans hm
  have he : 1-1/m ≠ 0 := sub_ne_zero.mpr ((div_lt_one mp).mpr hm).ne'
  have hg : max (1-(1+v)*phase m a s) 0 =
      max ((1+v)*phase m a s-1) 0 + 1-(1+v)*phase m a s := by
    rcases le_total ((1+v)*phase m a s) 1 with h|h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  unfold window clipping gridStep
  rw [hg]
  field_simp
  ring

theorem window_mean {m a v : ℝ} (hv : 0 < v) (hm : 1+v < m) (ha : 1 ≤ a) (hb : a ≤ m) :
    IntervalIntegrable (fun s => window m a v s/s) volume 1 m ∧
    (∫ s in (1:ℝ)..m, window m a v s/s) = Real.log (m/(1+v)) := by
  have mp : 1 < m := by linarith
  obtain ⟨hc,ec⟩ := clipping_mean hv hm ha hb
  obtain ⟨hg,eg⟩ := step_mean mp ha hb
  have hi : IntervalIntegrable (fun x => 1/x) volume 1 m :=
    ContinuousOn.intervalIntegrable_of_Icc mp.le (continuousOn_const.div continuousOn_id
      fun _ h => (one_pos.trans_le h.1).ne')
  have hn : (0:ℝ) ∉ uIcc 1 m := by
    rw [uIcc_of_le mp.le]
    exact fun h => one_pos.not_ge h.1
  have e : (fun s => window m a v s/s) =
      fun s => clipping m a v s/s + 1/s - v*(gridStep m a s/s) := by
    funext s
    rw [window_eq mp,sub_div,add_div,mul_div_assoc]
  rw [e]
  refine ⟨(hc.add hi).sub (hg.const_mul v),?_⟩
  rw [intervalIntegral.integral_sub (hc.add hi) (hg.const_mul v),
      intervalIntegral.integral_add hc hi, intervalIntegral.integral_const_mul, ec, eg,
      integral_one_div hn, div_one, Real.log_div (one_pos.trans mp).ne' (by positivity)]
  ring

end Reservations.Grid
