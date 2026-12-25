import Reservations.GridAtoms

/-!
# Finite sums of threshold contributions
Weights include the corresponding breakpoint cost. A zero breakpoint may
be assigned any phase since its weight is zero. Signed step coefficients
are allowed, in particular for Kruskal's rank function.
-/
noncomputable section
namespace Reservations.Grid
open Column Set MeasureTheory intervalIntegral
set_option maxHeartbeats 1500000

def Mean (f : ℝ → ℝ) (y : ℝ) : Prop :=
  IntervalIntegrable (fun s => f s/s) volume 1 (mu:ℝ) ∧ gridIntegral f = y

theorem Mean.smul {f : ℝ → ℝ} {y : ℝ} (hf : Mean f y) (a : ℝ) :
    Mean (fun s => a*f s) (a*y) := by
  constructor
  · simp only [mul_div_assoc]
    exact hf.1.const_mul a
  · unfold gridIntegral
    simp only [mul_div_assoc]
    rw [intervalIntegral.integral_const_mul]
    exact congrArg (a * ·) hf.2

theorem Mean.sub {f g : ℝ → ℝ} {y z : ℝ} (hf : Mean f y) (hg : Mean g z) :
    Mean (fun s => f s-g s) (y-z) := by
  constructor
  · simp only [sub_div]
    exact hf.1.sub hg.1
  · unfold gridIntegral
    simp only [sub_div]
    rw [intervalIntegral.integral_sub hf.1 hg.1]
    exact congrArg₂ (· - ·) hf.2 hg.2

variable {ι : Type} [Fintype ι]

theorem Mean.sum {f : ι → ℝ → ℝ} {y : ι → ℝ} (h : ∀ i, Mean (f i) (y i)) :
    Mean (fun s => ∑ i, f i s) (∑ i, y i) := by
  have aux : ∀ i ∈ (Finset.univ : Finset ι),
      IntervalIntegrable (fun s => f i s/s) volume 1 (mu:ℝ) := fun i _ => (h i).1
  constructor
  · simp only [Finset.sum_div]
    have eq : (fun s => ∑ i, f i s/s) = ∑ i, (fun s => f i s/s) := by
      funext s
      rw [Finset.sum_apply]
    rw [eq]
    exact IntervalIntegrable.sum _ aux
  · unfold gridIntegral
    simp only [Finset.sum_div]
    rw [intervalIntegral.integral_finsetSum aux]
    exact Finset.sum_congr rfl fun i _ => (h i).2

structure Data (ι : Type) [Fintype ι] (Δ : ℝ) where
  a : ι → ℝ
  lo : ∀ i, 1 ≤ a i
  hi : ∀ i, a i ≤ (mu:ℝ)
  defect : ι → ℝ
  mass : ι → ℝ
  truncated : ι → ℝ
  sumDefect : ∑ i, defect i = Δ
  nn : 0 ≤ Δ
  unit : ∑ i, mass i = 1
  positive : 0 ≤ ∑ i, truncated i

variable {Δ : ℝ}

def Data.H (d : Data ι Δ) (s : ℝ) : ℝ :=
  ∑ i, d.defect i * gridStep (mu:ℝ) (d.a i) s
def Data.D (d : Data ι Δ) (s : ℝ) : ℝ :=
  ∑ i, d.mass i * clipping (mu:ℝ) (d.a i) (u:ℝ) s
def Data.residual (d : Data ι Δ) (s : ℝ) : ℝ :=
  ((P:ℝ)-3.74)/2 * ∑ i, d.truncated i *
    (window (mu:ℝ) (d.a i) (u:ℝ) s - (Lminus:ℝ)*gridStep (mu:ℝ) (d.a i) s)

theorem Data.step (d : Data ι Δ) (i : ι) : Mean (gridStep (mu:ℝ) (d.a i)) 1 :=
  step_mean mu_gt (d.lo i) (d.hi i)

theorem u_small : 1+(u:ℝ) < (mu:ℝ) := by exact_mod_cast (by decide +kernel : 1+u < mu)

theorem Data.hmean (d : Data ι Δ) : Mean d.H Δ := by
  have h := Mean.sum fun i => (d.step i).smul (d.defect i)
  simp only [mul_one,d.sumDefect] at h
  exact h

theorem Data.dmean (d : Data ι Δ) : Mean d.D ((u:ℝ)-Real.log (1+(u:ℝ))) := by
  have c (i : ι) : Mean (clipping (mu:ℝ) (d.a i) (u:ℝ)) ((u:ℝ)-Real.log (1+(u:ℝ))) :=
    clipping_mean Analysis.u_pos u_small (d.lo i) (d.hi i)
  have h := Mean.sum fun i => (c i).smul (d.mass i)
  rw [← Finset.sum_mul, d.unit, one_mul] at h
  exact h

theorem Data.rmean (d : Data ι Δ) :
    Mean d.residual (((P:ℝ)-3.74)/2 * (∑ i, d.truncated i) *
      (Real.log ((mu:ℝ)/(1+(u:ℝ)))-(Lminus:ℝ))) := by
  have w (i : ι) : Mean (window (mu:ℝ) (d.a i) (u:ℝ)) (Real.log ((mu:ℝ)/(1+(u:ℝ)))) :=
    window_mean Analysis.u_pos u_small (d.lo i) (d.hi i)
  have h := Mean.sum fun i => ((w i).sub ((d.step i).smul (Lminus:ℝ))).smul (d.truncated i)
  simp only [mul_one, ← Finset.sum_mul] at h
  rw [mul_assoc]
  exact h.smul _

theorem phase_cont {m a s : ℝ} (h : s ≠ a) : ContinuousAt (phase m a) s := by
  rcases lt_or_gt_of_ne h with h|h
  · refine (continuousAt_id.div_const a).congr ?_
    filter_upwards [gt_mem_nhds h] with x hx
    simp only [phase, id_eq, ite_eq_left (show x ≤ a from le_of_lt hx)]
  · refine (continuousAt_id.div_const (a*m)).congr ?_
    filter_upwards [lt_mem_nhds h] with x hx
    simp only [phase, id_eq, ite_eq_right (show ¬ x ≤ a from not_le_of_gt hx)]

def Data.shifts (d : Data ι Δ) : ShiftData Δ where
  H := d.H
  D := d.D
  residual := d.residual
  events := Finset.univ.image d.a
  hnn := d.nn
  hi := d.hmean.1
  di := d.dmean.1
  ri := d.rmean.1
  hm := d.hmean.2
  dm := d.dmean.2
  rm := by
    rw [d.rmean.2]
    have hp : 3.74 < (P:ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : (374:ℚ)/100 < P)
      push_cast at h
      norm_num at h ⊢
      exact h
    exact mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hp.le) (by norm_num)) d.positive)
      (sub_nonneg.mpr Analysis.shift_log)
  cont := by
    intro s _ he
    have hp (i : ι) : ContinuousAt (phase (mu:ℝ) (d.a i)) s :=
      phase_cont (fun h => he (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,h.symm⟩))
    unfold gridObjective Data.H Data.D Data.residual window clipping gridStep
    fun_prop (disch := first | exact ne_of_gt (one_pos.trans mu_gt) | exact ne_of_gt (sub_pos.mpr ((div_lt_one (one_pos.trans mu_gt)).mpr mu_gt)) | exact hp _)

theorem Data.rational_shift (d : Data ι Δ) :
    ∃ s : ℚ, (s:ℝ) ∈ Ioo (1:ℝ) (mu:ℝ) ∧ (s:ℝ) ∉ Finset.univ.image d.a ∧
      gridObjective d.H d.D d.residual s < shiftLimit Δ :=
  d.shifts.choose

end Reservations.Grid
