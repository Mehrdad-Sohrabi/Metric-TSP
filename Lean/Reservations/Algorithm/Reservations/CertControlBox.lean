import Reservations.CertControls

/-!
# Certifying an entire real box by one Boolean trial

`trial_sound` connects the checker's integer operations to all points of
a real box. Its premises bound the integer data and require a successful
trial. It returns the lower bound for the real-valued form with these
input coefficients. Enclosing the rest law and prices by these inputs is
a separate task.
-/
namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace IntBox

/-- Reindex the unrolled `ctrls` inputs by binary arguments. -/
def ofInputs (V A lo hi dl dh : ℕ) (low : Bool) (H0 H1 e1 e2 pmin : ℕ) (e : EM) : IntBox :=
  let w (t : Bool) := if t then hi else lo
  let m (t : Bool) := 100 + (V + w t)
  let delta (t : Bool) := min (w t) (200 - w t)
  { p := fun t => Nat.max pmin (m t)
    m := m
    d := fun i => if i then dh else dl
    t := fun l => if l then cond low (H1+e1) H1 else cond low (H0+e1) H0
    A := A
    Y := fun u t => if u then w t + delta t else w t
    Z := fun v t => if v then w t - delta t else w t
    e := e
    margin := cond low 0 e2 }

theorem valid_inputs {V A lo hi dl dh : ℕ} {low : Bool} {H0 H1 e1 e2 pmin : ℕ} {e : EM}
    (hA : A ≤ 100000000) (hlo : lo ≤ 200) (hhi : hi ≤ 200)
    (hdl : dl ≤ 100) (hdh : dh ≤ 100) :
    (ofInputs V A lo hi dl dh low H0 H1 e1 e2 pmin e).Valid := by
  refine ⟨?_, ?_, hA, ?_, ?_⟩
  · intro i; cases i <;> simp [ofInputs] <;> assumption
  · intro t; simp [ofInputs]
  · intro u t; cases u <;> cases t <;> simp [ofInputs] <;> omega
  · intro v t; cases v <;> cases t <;> simp [ofInputs] <;> omega

def array (B : IntBox) : Ctrl :=
  ⟨B.ctrl 0 0 0, B.ctrl 0 0 1, B.ctrl 0 0 2,
    B.ctrl 0 1 0, B.ctrl 0 1 1, B.ctrl 0 1 2,
    B.ctrl 0 2 0, B.ctrl 0 2 1, B.ctrl 0 2 2,
    B.ctrl 0 3 0, B.ctrl 0 3 1, B.ctrl 0 3 2,
    B.ctrl 0 4 0, B.ctrl 0 4 1, B.ctrl 0 4 2,
    B.ctrl 1 0 0, B.ctrl 1 0 1, B.ctrl 1 0 2,
    B.ctrl 1 1 0, B.ctrl 1 1 1, B.ctrl 1 1 2,
    B.ctrl 1 2 0, B.ctrl 1 2 1, B.ctrl 1 2 2,
    B.ctrl 1 3 0, B.ctrl 1 3 1, B.ctrl 1 3 2,
    B.ctrl 1 4 0, B.ctrl 1 4 1, B.ctrl 1 4 2,
    B.ctrl 2 0 0, B.ctrl 2 0 1, B.ctrl 2 0 2,
    B.ctrl 2 1 0, B.ctrl 2 1 1, B.ctrl 2 1 2,
    B.ctrl 2 2 0, B.ctrl 2 2 1, B.ctrl 2 2 2,
    B.ctrl 2 3 0, B.ctrl 2 3 1, B.ctrl 2 3 2,
    B.ctrl 2 4 0, B.ctrl 2 4 1, B.ctrl 2 4 2⟩

/-- This is definitional equality. No assumptions on the input data are needed. -/
theorem array_eq (V A lo hi dl dh : ℕ) (low : Bool) (H0 H1 e1 e2 pmin : ℕ) (e : EM) :
    (ofInputs V A lo hi dl dh low H0 H1 e1 e2 pmin e).array =
      ctrls V A lo hi dl dh low H0 H1 e1 e2 pmin e := by
  rfl

def allPass (c : Ctrl) :=
    copo c.c000 && copo c.c001 && copo c.c002 && copo c.c010 && copo c.c011&&
    copo c.c012 && copo c.c020 && copo c.c021 && copo c.c022 && copo c.c030&&
    copo c.c031 && copo c.c032 && copo c.c040 && copo c.c041 && copo c.c042&&
    copo c.c100 && copo c.c101 && copo c.c102 && copo c.c110 && copo c.c111&&
    copo c.c112 && copo c.c120 && copo c.c121 && copo c.c122 && copo c.c130&&
    copo c.c131 && copo c.c132 && copo c.c140 && copo c.c141 && copo c.c142&&
    copo c.c200 && copo c.c201 && copo c.c202 && copo c.c210 && copo c.c211&&
    copo c.c212 && copo c.c220 && copo c.c221 && copo c.c222 && copo c.c230&&
    copo c.c231 && copo c.c232 && copo c.c240 && copo c.c241 && copo c.c242

theorem pass_of_trial {V A lo hi dl dh : ℕ} {low : Bool} {H0 H1 e1 e2 pmin : ℕ} {e : EM}
    (h : trial V A lo hi dl dh low H0 H1 e1 e2 pmin e = true) :
    allPass (ofInputs V A lo hi dl dh low H0 H1 e1 e2 pmin e).array = true := by
  rw [array_eq]
  exact h

theorem pass_at (B : IntBox) (h : allPass B.array = true)
    {I T A : ℕ} (hI : I ≤ 2) (hT : T ≤ 4) (hA : A ≤ 2) :
    copo (B.ctrl I T A) = true := by
  simp only [allPass, Bool.and_eq_true] at h
  interval_cases I <;> interval_cases T <;> interval_cases A
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

/-- Convert a rounded copositive lower bound to the unrounded
class-sum inequality, keeping its positive margin. -/
theorem class_lower (B : IntBox) (ok : B.Valid) (h : allPass B.array = true)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i)
    {I T A : ℕ} (hI : I ≤ 2) (hT : T ≤ 4) (hA : A ≤ 2) :
    (4 * 100 ^ 5 * (B.margin : ℝ)) * csz I T A * (∑ i, z i)^2 ≤
      ∑ a, ∑ b, z a * z b * clsR B.reals (B.entry a b) I T A := by
  let C := B.ctrl I T A
  let s := (4 : ℝ) * 100 ^ 5 * csz I T A
  have hs : 0 < s := mul_pos (by norm_num) (csz_pos hI hT hA)
  have hc : 0 ≤ ∑ a, ∑ b, z a * z b * valM C a b :=
    copo_sound C (B.pass_at h hI hT hA) z hz
  have hle (a b : Fin 8) : (valM C a b + B.margin) * s ≤ clsR B.reals (B.entry a b) I T A := by
    exact (le_div_iff₀ hs).mp (le_sub_iff_add_le.mp (B.ctrl_le ok a b hI hT hA))
  calc
    _ ≤ ((∑ a, ∑ b, z a * z b * valM C a b) + (∑ i, z i)^2 * B.margin) * s := by
      rw [add_mul]
      have h0 := mul_nonneg hc hs.le
      dsimp only [s] at h0 ⊢
      linarith only [h0]
    _ = ∑ a, ∑ b, z a * z b * ((valM C a b + B.margin) * s) := by
      rw [sq, sum_mul]
      simp only [mul_sum, sum_mul, sum_add_distrib, mul_add, add_mul, mul_assoc]
    _ ≤ _ := sum_le_sum fun a _ => sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hle a b) (mul_nonneg (hz a) (hz b))

/-- The real-valued form corresponding to the integer box, in the original
units of the table. `d`, `t` and `α` here are fractions along the three axes. -/
noncomputable def realForm (B : IntBox) (z : Fin 8 → ℝ) (d t α : ℝ) : ℝ :=
  let X := B.reals
  ∑ a, ∑ b, z a * z b *
    boxEntry (affL t X.p0 X.p1 / 100) ((affL t X.m0 X.m1 - affL d X.dl X.dh) / 100)
      (affL d X.dl X.dh / 100) (YL X α t / 200) (ZL X α t / 200) (affL t X.t0 X.t1 / 10 ^ 8)
      (X.A / 10 ^ 8) (fun i j k => B.entry a b i j k / 10 ^ 8)

theorem realForm_ge (B : IntBox) (ok : B.Valid) (h : allPass B.array = true)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i)
    {d t α : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (ha : 0 ≤ α ∧ α ≤ 1) :
    (B.margin : ℝ) / 10 ^ 8 * (∑ i, z i)^2 ≤ B.realForm z d t α := by
  have he : (B.margin : ℝ) / 10 ^ 8 =
      (4 * 100 ^ 5 * (B.margin : ℝ)) / (4 * 100 ^ 5 * 10 ^ 8) := by ring
  rw [he]
  exact form_box_ge B.reals B.entry z _ hd ht ha fun _ _ _ hi hj hk =>
    B.class_lower ok h z hz (by omega) (by omega) (by omega)

end IntBox

/-- A successful integer trial certifies every point of this box. -/
theorem trial_sound {V A lo hi dl dh : ℕ} {low : Bool} {H0 H1 e1 e2 pmin : ℕ} {e : EM}
    (hA : A ≤ 100000000) (hlo : lo ≤ 200) (hhi : hi ≤ 200)
    (hdl : dl ≤ 100) (hdh : dh ≤ 100)
    (pass : trial V A lo hi dl dh low H0 H1 e1 e2 pmin e = true)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i)
    {d t α : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (ha : 0 ≤ α ∧ α ≤ 1) :
    let B := IntBox.ofInputs V A lo hi dl dh low H0 H1 e1 e2 pmin e
    (B.margin : ℝ) / 10 ^ 8 * (∑ i, z i)^2 ≤ B.realForm z d t α := by
  intro B
  exact B.realForm_ge (IntBox.valid_inputs hA hlo hhi hdl hdh) (IntBox.pass_of_trial pass)
    z hz hd ht ha

end Reservations.Exterior.CertKernel
