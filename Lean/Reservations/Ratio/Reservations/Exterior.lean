import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-!
Seven positions, parity of a surviving singleton, and the use of one extra
copy. The model concerns one proposing child of a single region. The required
hypothesis is that the loss of its only original exit has one of the four
forms in `Loss`. Each repair at an ancestor contributes on a whole support.
The geometric assertion that graph edits have these forms is separate.
-/

namespace Reservations.Exterior

inductive Position where
  | a | b | c | d | e | f | g
  deriving DecidableEq, Repr

structure Form where
  x : Bool
  y : Bool
  z : Bool
  deriving DecidableEq, Repr

def vector : Position → Form
  | .a => ⟨true, false, false⟩
  | .b => ⟨false, true, false⟩
  | .c => ⟨false, false, true⟩
  | .d => ⟨true, true, false⟩
  | .e => ⟨true, false, true⟩
  | .f => ⟨false, true, true⟩
  | .g => ⟨true, true, true⟩

def Form.add (a b : Form) : Form := ⟨a.x ^^ b.x, a.y ^^ b.y, a.z ^^ b.z⟩

def Form.eval (a : Form) : Position → Bool
  | .a => a.x
  | .b => a.y
  | .c => a.z
  | .d => a.x ^^ a.y
  | .e => a.x ^^ a.z
  | .f => a.y ^^ a.z
  | .g => a.x ^^ a.y ^^ a.z

def support (p : Position) : Position → Bool := (vector p).eval

def countOn (f : Position → Bool) : Nat :=
  (f .a).toNat + (f .b).toNat + (f .c).toNat + (f .d).toNat +
  (f .e).toNat + (f .f).toNat + (f .g).toNat

theorem support_card (p : Position) : countOn (support p) = 4 := by
  cases p <;> decide

theorem common_support (p q : Position) :
    ∃ dir, support dir p = true ∧ support dir q = true := by
  cases p <;> cases q <;>
    first
    | exact ⟨.a, rfl, rfl⟩
    | exact ⟨.b, rfl, rfl⟩
    | exact ⟨.c, rfl, rfl⟩
    | exact ⟨.d, rfl, rfl⟩
    | exact ⟨.e, rfl, rfl⟩
    | exact ⟨.f, rfl, rfl⟩

theorem Form.eval_add (a b : Form) (p : Position) :
    (a.add b).eval p = (a.eval p ^^ b.eval p) := by
  rcases a with ⟨a,b',c⟩
  rcases b with ⟨d,e,f⟩
  cases p <;> simp [Form.add, Form.eval, Bool.xor_left_comm, Bool.xor_comm]

theorem count_complement (s : Form) : 3 ≤ countOn (fun p => !(s.eval p)) := by
  rcases s with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> decide

theorem count_toggle_aux (a : Bool) : a.toNat ≤ (!a).toNat + 1 := by
  cases a <;> decide

def toggle (f : Position → Bool) (i : Position) : Position → Bool :=
  fun p => if p = i then !(f p) else f p

theorem count_toggle (f : Position → Bool) (i : Position) :
    countOn f ≤ countOn (toggle f i) + 1 := by
  have h := count_toggle_aux (f i)
  cases i <;> simp [countOn, toggle] <;> omega

theorem count_mono {f g : Position → Bool} (h : ∀ i, f i = true → g i = true) :
    countOn f ≤ countOn g := by
  have step (i) : (f i).toNat ≤ (g i).toNat := by
    cases hf : f i with
    | false => exact Nat.zero_le _
    | true => rw [h i hf]
  unfold countOn
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (step _) (step _)) (step _)) (step _))
    (step _)) (step _)) (step _)

theorem exists_one {f : Position → Bool} (h : 0 < countOn f) :
    ∃ i, f i = true := by
  apply Classical.byContradiction
  intro hc
  have h0 : f = fun _ => false := by
    funext i
    exact Bool.eq_false_iff.mpr (fun hi => hc ⟨i,hi⟩)
  rw [h0] at h
  exact (Nat.lt_irrefl 0) h

theorem exists_pair {f : Position → Bool} (h : 2 ≤ countOn f) :
    ∃ p q, p ≠ q ∧ f p = true ∧ f q = true := by
  obtain ⟨p,hp⟩ := exists_one (f := f) (by omega)
  apply Classical.byContradiction
  intro hc
  have hmono : countOn f ≤ countOn (fun i => decide (p = i)) := by
    apply count_mono
    intro i hi
    by_cases hh : p = i
    · exact decide_eq_true hh
    · exact (hc ⟨p,i,hh,hp,hi⟩).elim
  have hcard : countOn (fun i => decide (p = i)) = 1 := by
    cases p <;> decide
  omega

/-- A loss of the unique sampled exit at the merge containing it. -/
inductive Loss where
  | none
  | point (q : Position)
  | full (r : Position)
  | punctured (r q : Position) (h : support r q = true)

def Loss.lost : Loss → Position → Bool
  | .none, _ => false
  | .point q, p => decide (p = q)
  | .full r, p => support r p
  | .punctured r q _, p => support r p && decide (p ≠ q)

/-- A list has one entry per earlier repair incident to the child. -/
def repairParity (rs : List Position) (p : Position) : Bool :=
  rs.foldr (fun r x => support r p ^^ x) false

theorem repair_form (rs : List Position) : ∃ a : Form, repairParity rs = a.eval := by
  induction rs with
  | nil =>
    refine ⟨⟨false,false,false⟩, ?_⟩
    funext p
    cases p <;> rfl
  | cons r rs ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨(vector r).add a, ?_⟩
    funext p
    change (support r p ^^ repairParity rs p) = _
    rw [ha, Form.eval_add]
    rfl

/-- Odd exterior count in the seven positions before substitutions. -/
def oddAt (rs : List Position) (l : Loss) (p : Position) : Bool :=
  ! (repairParity rs p ^^ l.lost p)

theorem two_odd (rs : List Position) (l : Loss) : 2 ≤ countOn (oddAt rs l) := by
  obtain ⟨a,ha⟩ := repair_form rs
  cases l with
  | none =>
    have h : oddAt rs .none = fun p => !(a.eval p) := by
      funext p; simp [oddAt, Loss.lost, ha]
    rw [h]
    exact Nat.le_trans (by decide) (count_complement a)
  | point q =>
    have h : oddAt rs (.point q) = toggle (fun p => !(a.eval p)) q := by
      funext p
      by_cases e : p = q <;> simp [oddAt, ha, Loss.lost, toggle, e]
    rw [h]
    have h1 := count_complement a
    have h2 := count_toggle (fun p => !(a.eval p)) q
    omega
  | full r =>
    have h : oddAt rs (.full r) = fun p => !((a.add (vector r)).eval p) := by
      funext p; simp [oddAt, Loss.lost, ha, support, Form.eval_add]
    rw [h]
    exact Nat.le_trans (by decide) (count_complement _)
  | punctured r q hq =>
    have h : oddAt rs (.punctured r q hq) =
        toggle (fun p => !((a.add (vector r)).eval p)) q := by
      funext p
      by_cases hpos : p = q
      · subst p
        change (vector r).eval q = true at hq
        simp [oddAt, ha, Loss.lost, support, toggle, Form.eval_add, hq]
      · simp [oddAt, ha, Loss.lost, support, toggle, Form.eval_add, hpos]
    rw [h]
    have h1 := count_complement (a.add (vector r))
    have h2 := count_toggle (fun p => !((a.add (vector r)).eval p)) q
    omega

theorem two_reservations (rs : List Position) (l : Loss) :
    ∃ p q dir, p ≠ q ∧ oddAt rs l p = true ∧ oddAt rs l q = true ∧
      support dir p = true ∧ support dir q = true := by
  obtain ⟨p,q,hpq,hp,hq⟩ := exists_pair (two_odd rs l)
  obtain ⟨dir,hdp,hdq⟩ := common_support p q
  exact ⟨p,q,dir,hpq,hp,hq,hdp,hdq⟩

theorem one_after_extra (rs : List Position) (l : Loss) (q : Position) :
    ∃ p, toggle (oddAt rs l) q p = true := by
  apply exists_one
  have h := two_odd rs l
  have h' := count_toggle (oddAt rs l) q
  omega

end Reservations.Exterior

namespace Reservations.Exterior

open Finset

/-- Finite law, including zero-mass outcomes for convenient common support. -/
structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  normalized : ∑ i, mass i = 1

namespace Law

variable {Ω I T : Type*} [Fintype Ω] (p : Law Ω)

noncomputable def avg (f : Ω → ℝ) : ℝ := ∑ i, p.mass i * f i

theorem avg_const (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, p.normalized, one_mul]

theorem avg_add (f g : Ω → ℝ) :
    p.avg (fun i => f i + g i) = p.avg f + p.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : Ω → ℝ) :
    p.avg (fun i => f i - g i) = p.avg f - p.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_smul (c : ℝ) (f : Ω → ℝ) :
    p.avg (fun i => c * f i) = c * p.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_sum (s : Finset I) (f : I → Ω → ℝ) :
    p.avg (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, p.avg (f j) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : p.avg f ≤ p.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

theorem positive_outcome : ∃ i, 0 < p.mass i := by
  by_contra! h
  have hh := sum_nonpos (s := (univ : Finset Ω)) (fun i _ => h i)
  rw [p.normalized] at hh
  exact one_pos.not_ge hh

/-- The selected branch has positive weight, even if some branches have zero mass. -/
theorem exists_above (f : Ω → ℝ) : ∃ i, 0 < p.mass i ∧ p.avg f ≤ f i := by
  obtain ⟨j,hj⟩ := p.positive_outcome
  by_contra! h
  have hs : p.avg f < p.avg (fun _ => p.avg f) := by
    apply sum_lt_sum
    · intro i _
      rcases (p.nonneg i).eq_or_lt with he | hi
      · rw [← he, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h i hi).le hi.le
    · exact ⟨j, mem_univ _, mul_lt_mul_of_pos_left (h j hj) hj⟩
  rw [p.avg_const] at hs
  exact hs.false

theorem exists_below (f : Ω → ℝ) : ∃ i, 0 < p.mass i ∧ f i ≤ p.avg f := by
  obtain ⟨i, hi, hv⟩ := p.exists_above (fun i => 0 - f i)
  rw [p.avg_sub (fun _ => 0) f, p.avg_const] at hv
  exact ⟨i, hi, by linarith only [hv]⟩

private theorem prod_mono {b g : I → ℝ} (s : Finset I)
    (hb : ∀ i, 0 ≤ b i) (hg : ∀ i, b i ≤ g i) :
    ∏ i ∈ s, b i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact mul_le_mul (hg i) ih (prod_nonneg (fun j _ => hb j)) ((hb i).trans (hg i))

/-- Two factors with nonnegative increments which cannot occur together. -/
theorem avg_exclusive_pair {a b : ℝ} {f g : Ω → ℝ}
    (hf : ∀ w, a ≤ f w) (hg : ∀ w, b ≤ g w)
    (hex : ∀ w, f w = a ∨ g w = b) :
    p.avg (fun w => f w * g w) ≤ p.avg f * p.avg g := by
  have hid : (fun w => f w * g w) = (fun w => a * g w + b * f w - a * b) := by
    funext w
    rcases hex w with h | h <;> rw [h] <;> ring
  have hfa : a ≤ p.avg f := (p.avg_const a).symm.le.trans (p.avg_mono hf)
  have hgb : b ≤ p.avg g := (p.avg_const b).symm.le.trans (p.avg_mono hg)
  rw [hid, p.avg_sub (fun w => a * g w + b * f w) (fun _ => a * b),
      p.avg_add (fun w => a * g w) (fun w => b * f w),
      p.avg_smul a g, p.avg_smul b f, p.avg_const]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hfa) (sub_nonneg.mpr hgb)]

/-- At most one child's failure factor can increase on each draw. -/
theorem avg_exclusive_product (s : Finset I) (base : I → ℝ) (next : I → Ω → ℝ)
    (hb : ∀ i, 0 ≤ base i) (hn : ∀ i w, base i ≤ next i w)
    (hex : ∀ i j, i ≠ j → ∀ w, next i w = base i ∨ next j w = base j) :
    p.avg (fun w => ∏ i ∈ s, next i w) ≤ ∏ i ∈ s, p.avg (next i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p.avg_const]
  | @insert i s hi ih =>
    have hr : ∀ w, ∏ j ∈ s, base j ≤ ∏ j ∈ s, next j w :=
      fun w => prod_mono s hb (fun j => hn j w)
    have he : ∀ w, next i w = base i ∨ (∏ j ∈ s, next j w) = ∏ j ∈ s, base j := by
      intro w
      by_cases heq : next i w = base i
      · exact Or.inl heq
      right
      apply prod_congr rfl
      intro j hj
      exact (hex i j (fun hij => hi (hij ▸ hj)) w).resolve_left heq
    simp only [prod_insert hi]
    refine (p.avg_exclusive_pair (hn i) hr he).trans ?_
    have h0 : 0 ≤ p.avg (next i) := by
      rw [← p.avg_const 0]
      exact p.avg_mono fun w => (hb i).trans (hn i w)
    exact mul_le_mul_of_nonneg_left ih h0

/-- For a Bernoulli counter the remaining tail probability changes by a
fixed nonnegative increment on the outcomes that add a copy. -/
theorem counter_mean (a b r : ℝ) (h : a ≤ b) (extra : Ω → ℝ)
    (he : p.avg extra ≤ r) :
    p.avg (fun w => a + (b - a) * extra w) ≤ (1 - r)*a + r*b := by
  rw [p.avg_add (fun _ => a) (fun w => (b-a)*extra w), p.avg_const,
      p.avg_smul (b-a) extra]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h)]

/-- One step of conditional expectation in the seven-position construction.
The finite set indexes the future regions and constant-height intervals,
with interval length and regional price included in each coefficient.
No independence between different regions is needed. -/
theorem choose_draw (s : Finset T) (child : T → Finset I) (weight : T → ℝ)
    (base old : T → I → ℝ) (next : T → I → Ω → ℝ)
    (credit : Ω → ℝ) (current : ℝ)
    (hw : ∀ t, 0 ≤ weight t)
    (hb : ∀ t i, 0 ≤ base t i)
    (hn : ∀ t i w, base t i ≤ next t i w)
    (hex : ∀ t i j, i ≠ j → ∀ w, next t i w = base t i ∨ next t j w = base t j)
    (hpay : ∀ t i, p.avg (next t i) ≤ old t i)
    (hcurrent : current ≤ p.avg credit) :
    ∃ w, 0 < p.mass w ∧
      current + ∑ t ∈ s, weight t * (1 - ∏ i ∈ child t, old t i)
      ≤ credit w + ∑ t ∈ s, weight t * (1 - ∏ i ∈ child t, next t i w) := by
  let future (t : T) (w : Ω) := weight t * (1 - ∏ i ∈ child t, next t i w)
  obtain ⟨w, hwpos, hgain⟩ :=
    p.exists_above (fun w => credit w + ∑ t ∈ s, future t w)
  refine ⟨w, hwpos, le_trans ?_ hgain⟩
  rw [p.avg_add credit (fun w => ∑ t ∈ s, future t w), p.avg_sum s future]
  apply add_le_add hcurrent
  apply sum_le_sum
  intro t _
  have hp := p.avg_exclusive_product (child t) (base t) (next t) (hb t) (hn t) (hex t)
  have h0 (i : I) : 0 ≤ p.avg (next t i) := by
    rw [← p.avg_const 0]
    exact p.avg_mono (fun w => (hb t i).trans (hn t i w))
  have hp' := hp.trans (prod_mono (child t) h0 (hpay t))
  unfold future
  rw [p.avg_smul (weight t) (fun w => 1 - ∏ i ∈ child t, next t i w),
      p.avg_sub (fun _ => 1) (fun w => ∏ i ∈ child t, next t i w), p.avg_const]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp' 1) (hw t)

/-- Total variation on the finite set of samples. -/
noncomputable def tv (q : Law Ω) : ℝ := (∑ w, |p.mass w - q.mass w|) / 2

theorem avg_difference (q : Law Ω) (f : Ω → ℝ) (lo hi : ℝ)
    (hf : ∀ w, lo ≤ f w ∧ f w ≤ hi) :
    p.avg f - q.avg f ≤ p.tv q * (hi - lo) := by
  let c := (lo+hi)/2
  have mid (w : Ω) : |f w - c| ≤ (hi-lo)/2 := by
    unfold c
    exact abs_le.mpr ⟨by linarith [(hf w).1], by linarith [(hf w).2]⟩
  calc
    p.avg f - q.avg f =
        p.avg (fun w => f w - c) - q.avg (fun w => f w - c) := by
          rw [p.avg_sub f (fun _ => c), q.avg_sub f (fun _ => c),
              p.avg_const, q.avg_const]
          ring
    _ ≤ ∑ w, |p.mass w - q.mass w| * ((hi-lo)/2) := by
      unfold avg
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro w _
      rw [← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (mid w) (abs_nonneg _)
    _ = p.tv q * (hi-lo) := by rw [← sum_mul, tv]; ring

/-- The approximation error is charged once, to the unconditional law.
No lower bound on the probability of a selected branch is needed. -/
theorem approximate_sample (ideal : Law Ω) (f : Ω → ℝ)
    (n : ℝ) (hn : 3 ≤ n)
    (hf : ∀ w, -(n+1) ≤ f w ∧ f w ≤ n/2)
    (htv : p.tv ideal ≤ 1 / (10^14 * n)) :
    ∃ w, 0 < p.mass w ∧ f w < ideal.avg f + 1/10^13 := by
  obtain ⟨w,hp,hw⟩ := p.exists_below f
  refine ⟨w,hp, hw.trans_lt ?_⟩
  have hwidth : 0 ≤ n/2 - -(n+1) := by linarith
  have h0 : 0 < n := by linarith
  have herr : 1 / (10^14 * n) * (n/2 - -(n+1)) < (1:ℝ)/10^13 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 10^14 * n)]
    linarith
  have h := (p.avg_difference ideal f (-(n+1)) (n/2) hf).trans_lt
    ((mul_le_mul_of_nonneg_right htv hwidth).trans_lt herr)
  linarith only [h]

end Law
end Reservations.Exterior
/-! ### Variation along a log-linear tilt

The interpolation at lines 716–728 of the manuscript is proved below using a
bounded event indicator and an independent copy. This avoids integration of
a piecewise differentiable absolute value.
-/
namespace Reservations.Exterior.Law
open Finset

variable {Ω I J : Type*} [Fintype Ω] (p : Law Ω)

noncomputable def cov (f g : Ω → ℝ) : ℝ :=
  p.avg (fun w => f w * g w) - p.avg f * p.avg g

theorem cov_comm (f g : Ω → ℝ) : p.cov f g = p.cov g f := by
  unfold cov
  rw [mul_comm (p.avg f)]
  congr 2
  funext w
  exact mul_comm _ _

theorem cov_sub (f g h : Ω → ℝ) :
    p.cov (fun w => f w - g w) h = p.cov f h - p.cov g h := by
  unfold cov
  simp only [sub_mul, avg_sub]
  ring

theorem cov_const (c : ℝ) (g : Ω → ℝ) : p.cov (fun _ => c) g = 0 := by
  rw [cov, avg_const, avg_smul, sub_self]

theorem cov_sum (s : Finset I) (f : I → Ω → ℝ) (g : Ω → ℝ) :
    p.cov (fun w => ∑ i ∈ s, f i w) g = ∑ i ∈ s, p.cov (f i) g := by
  unfold cov
  simp only [sum_mul, avg_sum, sum_sub_distrib]

theorem cov_smul (c : ℝ) (f g : Ω → ℝ) :
    p.cov (fun w => c * f w) g = c * p.cov f g := by
  unfold cov
  simp only [mul_assoc, avg_smul, mul_sub, mul_assoc]

theorem avg_mul_const (c : ℝ) (g : Ω → ℝ) :
    p.avg (fun w => g w * c) = p.avg g * c := by
  unfold avg
  simp only [← mul_assoc, sum_mul]

/-- Symmetrization by an independent copy. -/
theorem cov_copy (f g : Ω → ℝ) :
    2 * p.cov f g =
      p.avg (fun w => p.avg (fun v => (f w - f v) * (g w - g v))) := by
  have hin (w : Ω) :
      p.avg (fun v => (f w - f v) * (g w - g v)) =
        (f w * g w - f w * p.avg g) -
          (p.avg f * g w - p.avg (fun v => f v * g v)) := by
    simp only [sub_mul, mul_sub]
    rw [avg_sub, avg_sub, avg_sub, avg_const,
        avg_smul (p := p) (f w) g, avg_mul_const (p := p) (g w) f]
    ring
  simp_rw [hin]
  rw [avg_sub, avg_sub, avg_sub, avg_const, p.avg_mul_const (p.avg g) f,
      p.avg_smul (p.avg f) g]
  unfold cov
  ring

private theorem discrete_gain (a b : ℕ) (u v : ℝ)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    (u-v) * ((a:ℝ) - b) ≤ ((a:ℝ)-b)*((a:ℝ)-b) := by
  rcases lt_trichotomy a b with h | h | h
  · have hh : (a:ℝ)+1 ≤ b := by
      rw [← Nat.cast_succ]
      exact Nat.cast_le.mpr h
    exact mul_le_mul_of_nonpos_right (by linarith) (by linarith)
  · rw [h, sub_self, mul_zero, mul_zero]
  · have hh : (b:ℝ)+1 ≤ a := by
      rw [← Nat.cast_succ]
      exact Nat.cast_le.mpr h
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/-- An event's covariance with an integer count is at most the variance. -/
theorem cov_le_variance (f : Ω → ℝ) (u : Ω → ℕ)
    (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1) :
    p.cov f (fun w => (u w : ℝ)) ≤
      p.cov (fun w => (u w : ℝ)) (fun w => (u w : ℝ)) := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [p.cov_copy f, p.cov_copy]
  exact p.avg_mono fun w => p.avg_mono fun v =>
    discrete_gain (u w) (u v) (f w) (f v) (hf w) (hf v)

/-- The unnormalized moment under an exponential change of measure. -/
noncomputable def moment (H f : Ω → ℝ) (t : ℝ) :=
  ∑ w, p.mass w * Real.exp (t * H w) * f w

theorem partition_pos (H : Ω → ℝ) (t : ℝ) :
    0 < p.moment H (fun _ => 1) t := by
  obtain ⟨w, hw⟩ := p.positive_outcome
  apply sum_pos'
  · intro v _
    exact mul_nonneg (mul_nonneg (p.nonneg v) (Real.exp_pos _).le) zero_le_one
  · exact ⟨w, mem_univ _, mul_pos (mul_pos hw (Real.exp_pos _)) one_pos⟩

/-- Each sample weight is multiplied by exp(t H), then renormalized. -/
noncomputable def tilt (H : Ω → ℝ) (t : ℝ) : Law Ω where
  mass w := p.mass w * Real.exp (t * H w) / p.moment H (fun _ => 1) t
  nonneg w := div_nonneg (mul_nonneg (p.nonneg w) (Real.exp_pos _).le)
    (p.partition_pos H t).le
  normalized := by
    simp only [div_eq_mul_inv, ← sum_mul]
    have h : ∑ w, p.mass w * Real.exp (t * H w) = p.moment H (fun _ => 1) t :=
      by simp [moment]
    rw [h, mul_inv_cancel₀ (p.partition_pos H t).ne']

theorem tilt_avg (H f : Ω → ℝ) (t : ℝ) :
    (p.tilt H t).avg f = p.moment H f t / p.moment H (fun _ => 1) t := by
  change ∑ w, (p.mass w * Real.exp (t * H w) / _) * f w = _
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul, moment]

theorem tilt_avg_zero (H f : Ω → ℝ) : (p.tilt H 0).avg f = p.avg f := by
  rw [tilt_avg]; simp [moment, p.normalized, avg]

theorem moment_deriv (H f : Ω → ℝ) (t : ℝ) :
    HasDerivAt (p.moment H f) (p.moment H (fun w => f w * H w) t) t := by
  unfold moment
  apply HasDerivAt.fun_sum (A := fun w x => p.mass w * Real.exp (x * H w) * f w)
  intro w _
  have h := (((hasDerivAt_id' t).mul_const (H w)).exp.const_mul (p.mass w)).mul_const (f w)
  convert h using 1
  ring

/-- Log-linear interpolation differentiates averages into covariances. -/
theorem tilt_deriv (H f : Ω → ℝ) (t : ℝ) :
    HasDerivAt (fun x => (p.tilt H x).avg f) ((p.tilt H t).cov f H) t := by
  simp_rw [cov, tilt_avg]
  have hd := (p.moment_deriv H f t).fun_div
    (p.moment_deriv H (fun _ => 1) t) (p.partition_pos H t).ne'
  simp only [one_mul] at hd
  convert hd using 1
  have h := (p.partition_pos H t).ne'
  field_simp

/-- For an integer count family with nonnegative pair covariances, the sum
of count derivatives dominates the derivative of every event probability. -/
theorem tilt_slope [Fintype J] (N : J → Ω → ℕ) (d : J → ℝ)
    (hd : ∀ j, 0 ≤ d j)
    (hc : ∀ i j, 0 ≤ p.cov (fun w => (N i w : ℝ)) (fun w => (N j w : ℝ)))
    (f : Ω → ℝ) (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1) :
    0 ≤ p.cov (fun w => (∑ j, (N j w : ℝ)) - f w) (fun w => ∑ j, d j * N j w) := by
  rw [cov_comm, p.cov_sum univ (fun j w => d j * N j w)]
  apply sum_nonneg
  intro i _
  rw [p.cov_smul (d i) (fun w => (N i w : ℝ))]
  apply mul_nonneg (hd i)
  rw [cov_comm, p.cov_sub (fun w => ∑ j, (N j w : ℝ)) f,
      p.cov_sum univ (fun j w => (N j w : ℝ))]
  exact sub_nonneg.mpr ((p.cov_le_variance f (N i) hf).trans
    (single_le_sum (fun j _ => hc j i) (mem_univ _)))

/-- A maximizing event for the signed endpoint difference. -/
theorem tv_event (q : Law Ω) :
    ∃ f : Ω → ℝ, (∀ w, 0 ≤ f w ∧ f w ≤ 1) ∧ p.tv q = p.avg f - q.avg f := by
  classical
  let f (w : Ω) : ℝ := if q.mass w ≤ p.mass w then 1 else 0
  refine ⟨f, fun w => by unfold f; split <;> norm_num, ?_⟩
  have h (w : Ω) :
      |p.mass w - q.mass w| =
        2 * (p.mass w * f w - q.mass w * f w) - (p.mass w - q.mass w) := by
    by_cases hw : q.mass w ≤ p.mass w
    · rw [abs_of_nonneg (sub_nonneg.mpr hw)]
      simp only [f, ite_eq_left hw]
      ring
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hw))]
      simp only [f, ite_eq_right hw]
      ring
  unfold tv avg
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
      p.normalized, q.normalized]
  ring

noncomputable def height [Fintype J] (N : J → Ω → ℕ) (d : J → ℝ) (w : Ω) : ℝ :=
  ∑ j, d j * N j w

/-- The finite tilt inequality, before expressing count increments in terms
of the edge marginals. The covariance hypothesis is needed only along
the interpolation segment. -/
theorem variation_le_counts [Fintype J] (N : J → Ω → ℕ) (d : J → ℝ)
    (hd : ∀ j, 0 ≤ d j)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i j, 0 ≤ (p.tilt (height N d) t).cov
      (fun w => (N i w : ℝ)) (fun w => (N j w : ℝ))) :
    (p.tilt (height N d) 1).tv p ≤
      ∑ j, ((p.tilt (height N d) 1).avg (fun w => (N j w : ℝ))
        - p.avg (fun w => (N j w : ℝ))) := by
  let H := height N d
  obtain ⟨f,hf,he⟩ := (p.tilt H 1).tv_event p
  let g := fun w => (∑ j, (N j w : ℝ)) - f w
  let G := fun t => (p.tilt H t).avg g
  have hm : MonotoneOn G (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1)
    · exact fun t _ => (p.tilt_deriv H g t).continuousAt.continuousWithinAt
    · exact fun t _ => (p.tilt_deriv H g t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [show deriv G t = (p.tilt H t).cov g H from (p.tilt_deriv H g t).deriv]
      exact (p.tilt H t).tilt_slope N d hd (hc t (interior_subset ht)) f hf
  have h := hm (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  unfold G g at h
  rw [tilt_avg_zero, avg_sub _ _ f, avg_sub _ _ f,
      p.avg_sum univ (fun i w => (N i w : ℝ)),
      avg_sum _ univ (fun i w => (N i w : ℝ))] at h
  rw [he, sum_sub_distrib]
  unfold H at *
  linarith only [h]

variable [Fintype I]

/-- A fixed total turns disjoint negative covariances into nested positive ones. -/
theorem nested_cov_nonneg (X : I → Ω → ℝ) (k : ℝ)
    (hk : ∀ w, ∑ i, X i w = k)
    (hcov : ∀ i j, i ≠ j → p.cov (X i) (X j) ≤ 0)
    (s t : Finset I) (hst : s ⊆ t) :
    0 ≤ p.cov (fun w => ∑ i ∈ s, X i w) (fun w => ∑ i ∈ t, X i w) := by
  classical
  have hcomp : (fun w => ∑ i ∈ t, X i w) = (fun w => k - ∑ i ∈ tᶜ, X i w) := by
    funext w
    exact eq_sub_of_add_eq ((sum_add_sum_compl t (fun i => X i w)).trans (hk w))
  rw [hcomp, cov_comm, p.cov_sub (fun _ => k) (fun w => ∑ i ∈ tᶜ, X i w),
    p.cov_const, p.cov_sum tᶜ X]
  apply sub_nonneg.mpr
  apply sum_nonpos
  intro i hi
  rw [cov_comm, cov_sum _ s X]
  apply sum_nonpos
  intro j hj
  exact hcov j i (by rintro rfl; exact (mem_compl.mp hi) (hst hj))

/-- Endpoint count increments are bounded by half the total marginal error. -/
theorem marginal_half (q : Law Ω) (X : I → Ω → ℝ) (k : ℝ)
    (hk : ∀ w, ∑ i, X i w = k) (s : Finset I) :
    p.avg (fun w => ∑ i ∈ s, X i w) - q.avg (fun w => ∑ i ∈ s, X i w) ≤
      (∑ i, |p.avg (X i) - q.avg (X i)|) / 2 := by
  classical
  let z (i : I) := p.avg (X i) - q.avg (X i)
  have hsum : ∑ i, z i = 0 := by
    unfold z
    rw [sum_sub_distrib, ← p.avg_sum univ X, ← q.avg_sum univ X, funext hk,
      avg_const, avg_const, sub_self]
  have hcomp : ∑ i ∈ s, z i + ∑ i ∈ sᶜ, z i = 0 :=
    (sum_add_sum_compl s z).trans hsum
  have hs : ∑ i ∈ s, z i ≤ ∑ i ∈ s, |z i| :=
    sum_le_sum fun _ _ => le_abs_self _
  have ht : -(∑ i ∈ sᶜ, z i) ≤ ∑ i ∈ sᶜ, |z i| :=
    (neg_le_abs _).trans (abs_sum_le_sum_abs z sᶜ)
  rw [p.avg_sum s X, q.avg_sum s X, ← sum_sub_distrib]
  change ∑ i ∈ s, z i ≤ (∑ i, |z i|) / 2
  linarith only [hcomp, hs, ht, sum_add_sum_compl s (fun i => |z i|)]

def prefixCount (X : I → Ω → ℕ) (s : Finset I) (w : Ω) : ℕ := ∑ i ∈ s, X i w

/-- The marginal-to-total-variation estimate for log-linear interpolation.
Take the chain to consist of the proper nonempty prefixes in decreasing
order of log weight increments. There are then exactly m−1 entries.
The input is fixed sample size and nonpositive pair covariances of distinct
edge indicators for each intermediate law. -/
theorem variation_le_marginals [Fintype J]
    (X : I → Ω → ℕ) (k : ℕ) (hk : ∀ w, ∑ i, X i w = k)
    (chain : J → Finset I)
    (nested : ∀ i j, chain i ⊆ chain j ∨ chain j ⊆ chain i)
    (d : J → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hcov : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i j, i ≠ j →
      (p.tilt (height (fun j => prefixCount X (chain j)) d) t).cov
        (fun w => (X i w : ℝ)) (fun w => (X j w : ℝ)) ≤ 0) :
    let q := p.tilt (height (fun j => prefixCount X (chain j)) d) 1
    q.tv p ≤ (Fintype.card J : ℝ) / 2 *
      ∑ i, |q.avg (fun w => (X i w : ℝ)) - p.avg (fun w => (X i w : ℝ))| := by
  let N := fun j => prefixCount X (chain j)
  let x := fun i w => (X i w : ℝ)
  have hsum (w : Ω) : ∑ i, x i w = k := by
    unfold x
    rw [← Nat.cast_sum, hk]
  have hcast (j : J) :
      (fun w => (N j w : ℝ)) = (fun w => ∑ i ∈ chain j, x i w) := by
    funext w; simp only [N, prefixCount, Nat.cast_sum, x]
  have hc : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i j, 0 ≤ (p.tilt (height N d) t).cov
      (fun w => (N i w : ℝ)) (fun w => (N j w : ℝ)) := by
    intro t ht i j
    rw [hcast i, hcast j]
    rcases nested i j with h | h
    · exact nested_cov_nonneg _ x k hsum (hcov t ht) _ _ h
    · rw [cov_comm]
      exact nested_cov_nonneg _ x k hsum (hcov t ht) _ _ h
  let q := p.tilt (height N d) 1
  refine (p.variation_le_counts N d hd hc).trans ?_
  calc
    _ ≤ ∑ _j : J, (∑ i, |q.avg (x i) - p.avg (x i)|) / 2 := by
      apply sum_le_sum
      intro j _
      rw [hcast j]
      exact q.marginal_half p x k hsum (chain j)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      change (Fintype.card J : ℝ) * ((∑ i, |q.avg (x i) - p.avg (x i)|) / 2) =
        (Fintype.card J : ℝ) / 2 * (∑ i, |q.avg (x i) - p.avg (x i)|)
      ring
end Reservations.Exterior.Law

/-! ### Convergence of the marginal adjustment algorithm

A law on a finite family of subsets models the feasibility witness. The
potential is log partition minus the feasible-law mean of the log score.
A direct logarithm inequality gives the same decrement as the Taylor
bound in the paper. The proof applies to general binary observations.
-/

namespace Reservations.Exterior.Law
open Finset

private theorem log_trapezoid (x : ℝ) (hx : 1 ≤ x) :
    2 * Real.log x ≤ x - x⁻¹ := by
  let F := fun t : ℝ => t - t⁻¹ - 2 * Real.log t
  have hder (t : ℝ) (ht : 0 < t) : HasDerivAt F ((1 - t⁻¹)^2) t := by
    have h := hasDerivAt_id' t
    have h' := (h.sub (h.inv ht.ne')).sub ((h.log ht.ne').const_mul 2)
    convert h' using 1
    field_simp
    ring
  have hm : MonotoneOn F (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (1:ℝ))
    · exact fun t ht => (hder t (one_pos.trans_le ht)).continuousAt.continuousWithinAt
    · exact fun t ht => (hder t (one_pos.trans_le (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hder t (one_pos.trans_le (interior_subset ht))).deriv]
      exact sq_nonneg _
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simpa [F, sub_nonneg] using h

/-- Binary update of a label of current marginal y and reference marginal x. -/
theorem marginal_decrement {x y α : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy1 : y ≤ 1) (hbad : x + α < y) (ha : 0 < α) (ha1 : α ≤ 1) :
    Real.log (1 - y * α / (1 + α)) + x * Real.log (1 + α) ≤ -(α^2/4) := by
  have hp : 0 < 1 + α := by linarith
  have hq : 0 < 1 - y * α / (1 + α) := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ hp]
    nlinarith
  have hlog : Real.log (1 + α) ≤ (2*α + α^2) / (2*(1+α)) := by
    have h := log_trapezoid (1+α) (by linarith)
    have hid : 1+α-(1+α)⁻¹ = (2*α + α^2)/(1+α) := by field_simp; ring
    rw [hid] at h
    field_simp at h ⊢
    linarith only [h]
  calc
    _ ≤ (1-y*α/(1+α)-1) + x*((2*α+α^2)/(2*(1+α))) :=
      add_le_add (Real.log_le_sub_one_of_pos hq) (mul_le_mul_of_nonneg_left hlog hx)
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_lt_mul_of_pos_right hbad ha,
        mul_le_mul_of_nonneg_right hx1 (sq_nonneg α),
        mul_le_mul_of_nonneg_right ha1 (sq_nonneg α)]

variable {Ω I : Type*} [Fintype Ω]

noncomputable def partition (H : Ω → ℝ) := ∑ w, Real.exp (H w)

theorem partition_positive [Nonempty Ω] (H : Ω → ℝ) : 0 < partition H :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

noncomputable def gibbs [Nonempty Ω] (H : Ω → ℝ) : Law Ω where
  mass w := Real.exp (H w) / partition H
  nonneg _ := div_nonneg (Real.exp_pos _).le (partition_positive H).le
  normalized := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (partition_positive H).ne'

variable [Nonempty Ω] (ref : Law Ω)

noncomputable def energy (H : Ω → ℝ) : ℝ := Real.log (partition H) - ref.avg H

omit [Nonempty Ω] in
theorem energy_nonneg (H : Ω → ℝ) : 0 ≤ ref.energy H := by
  apply sub_nonneg.mpr
  rw [← ref.avg_const (Real.log (partition H))]
  apply ref.avg_mono
  intro w
  have hp : Real.exp (H w) ≤ partition H :=
    single_le_sum (fun i _ => (Real.exp_pos (H i)).le) (mem_univ w)
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hp

noncomputable def lowerScore (H X : Ω → ℝ) (α : ℝ) (w : Ω) : ℝ :=
  H w - Real.log (1+α) * X w

theorem partition_lower (H X : Ω → ℝ) (hX : ∀ w, X w = 0 ∨ X w = 1)
    (α : ℝ) (ha : 0 < α) :
    partition (lowerScore H X α) =
      partition H * (1 - (gibbs H).avg X * α / (1+α)) := by
  have hpart : partition H * (gibbs H).avg X = ∑ w, Real.exp (H w) * X w := by
    unfold avg
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    change partition H * (Real.exp (H w) / partition H * X w) = _
    rw [← mul_assoc, mul_div_cancel₀ _ (partition_positive H).ne']
  rw [mul_sub, mul_one, ← mul_div_assoc, ← mul_assoc, hpart]
  unfold partition
  rw [sum_mul, div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  have hp : 0 < 1 + α := by linarith
  unfold lowerScore
  rcases hX w with h | h
  · simp [h]
  · rw [h, mul_one, Real.exp_sub, Real.exp_log hp]
    field_simp
    ring

omit [Nonempty Ω] in
theorem avg_binary (X : Ω → ℝ) (hX : ∀ w, X w = 0 ∨ X w = 1) :
    0 ≤ ref.avg X ∧ ref.avg X ≤ 1 := by
  constructor
  · rw [← ref.avg_const 0]
    exact ref.avg_mono (by intro w; rcases hX w with h | h <;> simp [h])
  · rw [← ref.avg_const 1]
    exact ref.avg_mono (by intro w; rcases hX w with h | h <;> simp [h])

theorem energy_step (H X : Ω → ℝ) (hX : ∀ w, X w = 0 ∨ X w = 1)
    (α : ℝ) (ha : 0 < α) (ha1 : α ≤ 1)
    (hbad : ref.avg X + α < (gibbs H).avg X) :
    ref.energy (lowerScore H X α) ≤ ref.energy H - α^2/4 := by
  obtain ⟨hx,hx1⟩ := ref.avg_binary X hX
  have hy1 := ((gibbs H).avg_binary X hX).2
  have hq : 0 < 1 - (gibbs H).avg X * α / (1+α) := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by linarith : 0 < 1 + α)]
    nlinarith
  unfold energy
  rw [partition_lower H X hX α ha, Real.log_mul (partition_positive H).ne' hq.ne']
  unfold lowerScore
  rw [ref.avg_sub H (fun w => Real.log (1 + α) * X w), ref.avg_smul _ X]
  linarith only [marginal_decrement hx hx1 hy1 hbad ha ha1]

/-- Recent updates come first in the list. -/
noncomputable def score (X : I → Ω → ℝ) (α : ℝ) : List I → Ω → ℝ
  | [] => fun _ => 0
  | i :: l => lowerScore (score X α l) (X i) α

/-- The next label can be chosen arbitrarily among the overfull marginals. -/
inductive Valid (X : I → Ω → ℝ) (α : ℝ) : List I → Prop
  | start : Valid X α []
  | step {i : I} {l : List I} : Valid X α l →
      ref.avg (X i) + α < (gibbs (score X α l)).avg (X i) →
      Valid X α (i :: l)

omit [Fintype Ω] [Nonempty Ω] in
theorem score_power (X : I → Ω → ℝ)
    (hX : ∀ i w, X i w = 0 ∨ X i w = 1) (α : ℝ) (ha : 0 < α)
    (l : List I) (w : Ω) :
    ∃ k : ℕ, k ≤ l.length ∧ Real.exp (score X α l w) = ((1+α)⁻¹)^k := by
  induction l with
  | nil => exact ⟨0, le_rfl, by simp [score]⟩
  | cons i l ih =>
    obtain ⟨k,hk,he⟩ := ih
    rw [score, lowerScore]
    rcases hX i w with h | h
    · exact ⟨k, Nat.le_succ_of_le hk, by simpa [h] using he⟩
    · refine ⟨k+1, Nat.succ_le_succ hk, ?_⟩
      rw [h, mul_one, Real.exp_sub, he, Real.exp_log (by linarith), pow_succ, div_eq_mul_inv]

omit [Nonempty Ω] in
theorem initial_energy (X : I → Ω → ℝ) (α : ℝ) :
    ref.energy (score X α []) = Real.log (Fintype.card Ω) := by
  simp [energy, score, partition, avg_const]

theorem walk_bound (X : I → Ω → ℝ) (hX : ∀ i w, X i w = 0 ∨ X i w = 1)
    (α : ℝ) (ha : 0 < α) (ha1 : α ≤ 1)
    (l : List I) (hv : Valid ref X α l) :
    ref.energy (score X α l) + l.length * (α^2/4) ≤ Real.log (Fintype.card Ω) := by
  induction hv with
  | start => simp [initial_energy]
  | @step i l _ hbad ih =>
    rw [score, List.length_cons, Nat.cast_add_one]
    linarith only [ih, ref.energy_step (score X α l) (X i) (hX i) α ha ha1 hbad]

/-- Termination from any current history with a strict remaining step budget. -/
theorem fit_from (X : I → Ω → ℝ) (hX : ∀ i w, X i w = 0 ∨ X i w = 1)
    (α : ℝ) (ha : 0 < α) (ha1 : α ≤ 1) (n : ℕ)
    (l : List I) (hv : Valid ref X α l)
    (hbudget : ref.energy (score X α l) < n * (α^2/4)) :
    ∃ l' : List I, Valid ref X α l' ∧ l'.length < l.length + n ∧
      ∀ i, (gibbs (score X α l')).avg (X i) ≤ ref.avg (X i) + α := by
  induction n generalizing l with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hbudget
    exact ((ref.energy_nonneg _).not_gt hbudget).elim
  | succ n ih =>
    by_cases h : ∀ i, (gibbs (score X α l)).avg (X i) ≤ ref.avg (X i) + α
    · exact ⟨l,hv,by omega,h⟩
    push Not at h
    obtain ⟨i,hi⟩ := h
    have hnext : ref.energy (score X α (i :: l)) < n * (α^2/4) := by
      rw [score]
      rw [Nat.cast_succ] at hbudget
      linarith only [hbudget, ref.energy_step (score X α l) (X i) (hX i) α ha ha1 hi]
    obtain ⟨l',hv',hlen,hle⟩ := ih (i::l) (.step hv hi) hnext
    exact ⟨l',hv',by simp only [List.length_cons] at hlen; omega,hle⟩

variable [Fintype I]

omit [Nonempty Ω] in
theorem marginal_l1 (q : Law Ω) (X : I → Ω → ℝ)
    (K : ℝ) (hsize : ∀ w, ∑ i, X i w = K)
    (α : ℝ) (ha : 0 ≤ α)
    (hfit : ∀ i, q.avg (X i) ≤ ref.avg (X i) + α) :
    ∑ i, |q.avg (X i) - ref.avg (X i)| ≤ 2 * Fintype.card I * α := by
  have hs : ∑ i, (q.avg (X i) - ref.avg (X i)) = 0 := by
    rw [sum_sub_distrib, ← q.avg_sum univ X, ← ref.avg_sum univ X,
        funext hsize, q.avg_const, ref.avg_const, sub_self]
  calc
    _ ≤ ∑ i, (2 * α - (q.avg (X i) - ref.avg (X i))) := by
      apply sum_le_sum
      intro i _
      exact abs_le.mpr ⟨by linarith only [ha], by linarith only [hfit i]⟩
    _ = _ := by
      rw [sum_sub_distrib, hs, sum_const, card_univ, nsmul_eq_mul]
      ring

/-- Marginal fit after fewer than n single-label divisions by 1+α.
The finite law ref is a feasibility witness and supplies the target vector.
All unnormalized weights are integer powers of the reciprocal of 1+α. -/
theorem fit (X : I → Ω → ℝ) (hX : ∀ i w, X i w = 0 ∨ X i w = 1)
    (K : ℝ) (hsize : ∀ w, ∑ i, X i w = K)
    (hc : Fintype.card Ω ≤ 2 ^ Fintype.card I)
    (α : ℝ) (ha : 0 < α) (ha1 : α ≤ 1) (n : ℕ)
    (hbudget : (Fintype.card I : ℝ) * Real.log 2 < n * (α^2/4)) :
    ∃ l : List I, Valid ref X α l ∧ l.length < n ∧
      (∀ i, (gibbs (score X α l)).avg (X i) ≤ ref.avg (X i) + α) ∧
      (∑ i, |(gibbs (score X α l)).avg (X i) - ref.avg (X i)| ≤
        2 * Fintype.card I * α) ∧
      ∀ w, ∃ k : ℕ, k < n ∧ Real.exp (score X α l w) = ((1+α)⁻¹)^k := by
  have hlog : Real.log (Fintype.card Ω) ≤ (Fintype.card I : ℝ) * Real.log 2 := by
    have hc' : (Fintype.card Ω : ℝ) ≤ 2 ^ Fintype.card I := by exact_mod_cast hc
    rw [← Real.log_pow]
    apply Real.log_le_log _ hc'
    exact Nat.cast_pos.mpr Fintype.card_pos
  have he : ref.energy (score X α []) < n * (α^2/4) := by
    rw [initial_energy]
    exact hlog.trans_lt hbudget
  obtain ⟨l,hv,hlen,hfit⟩ := ref.fit_from X hX α ha ha1 n [] .start he
  simp only [List.length_nil, zero_add] at hlen
  refine ⟨l, hv, hlen, hfit, ref.marginal_l1 _ X K hsize α ha.le hfit, ?_⟩
  intro w
  obtain ⟨k,hk,heq⟩ := score_power X hX α ha l w
  exact ⟨k, lt_of_le_of_lt hk hlen, heq⟩

end Reservations.Exterior.Law

/-! ### From two arbitrary product laws to the interpolation inequality -/
namespace Reservations.Exterior.Law
open Finset

private theorem make_gaps (s : Finset ℝ) (hs : s.Nonempty) :
    ∃ a ∈ s, ∃ d : ℝ → ℝ, (∀ x, 0 ≤ d x) ∧
      ∀ b ∈ s, b = a + ∑ c ∈ s.erase a, if c ≤ b then d c else 0 := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact (not_nonempty_empty hs).elim
  | insert z s hz ih =>
    by_cases he : s.Nonempty
    · obtain ⟨a, ha, d, hd, hb⟩ := ih he
      let m := s.max' he
      have hm : m ∈ s := s.max'_mem he
      let d' := fun x => if x = z then z - m else d x
      have hd' (x) : 0 ≤ d' x := by
        unfold d'
        split
        · exact sub_nonneg.mpr (hz m hm).le
        · exact hd _
      refine ⟨a, mem_insert_of_mem ha, d', hd', ?_⟩
      intro b h
      have hzs : z ∉ s.erase a := fun h =>
        (lt_irrefl z) (hz _ (mem_of_mem_erase h))
      rw [erase_insert_of_ne (hz a ha).ne', sum_insert hzs]
      have hsame : (∑ c ∈ s.erase a, if c ≤ b then d' c else 0) =
          ∑ c ∈ s.erase a, if c ≤ b then d c else 0 := by
        apply sum_congr rfl
        intro c hc
        simp [d', (hz c (mem_of_mem_erase hc)).ne]
      rw [hsame]
      rcases mem_insert.mp h with hbz | h
      · subst b
        have hall : (∑ c ∈ s.erase a, if c ≤ z then d c else 0) =
            ∑ c ∈ s.erase a, if c ≤ m then d c else 0 := by
          apply sum_congr rfl
          intro c hc
          have hcs := mem_of_mem_erase hc
          have hcm : c ≤ m := s.le_max' c hcs
          simp [hcm, (hz c hcs).le]
        rw [hall, ite_eq_left le_rfl]
        have heq : d' z = z - m := by simp [d']
        rw [heq]
        linarith only [hb m hm]
      · rw [ite_eq_right (hz b h).not_ge, zero_add]
        exact hb b h
    · have he' : s = ∅ := not_nonempty_iff_eq_empty.mp he
      subst s
      exact ⟨z, by simp, fun _ => 0, by simp, by simp⟩

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]

theorem gibbs_tilt (U H V : Ω → ℝ) (c t : ℝ)
    (h : ∀ w, V w = U w + t * H w + c) :
    (gibbs U).tilt H t = gibbs V := by
  have hz : partition V = partition U * (gibbs U).moment H (fun _ => 1) t * Real.exp c := by
    unfold partition moment
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro w _
    rw [h, Real.exp_add, Real.exp_add]
    change _ = partition U * (Real.exp (U w) / partition U * _ * 1) * _
    rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ (partition_positive U).ne']
  suffices he : ((gibbs U).tilt H t).mass = (gibbs V).mass by
    exact Law.mk.injEq _ _ _ _ _ _ |>.mpr he
  funext w
  change (Real.exp (U w) / partition U * Real.exp (t * H w)) /
    (gibbs U).moment H (fun _ => 1) t = Real.exp (V w) / partition V
  rw [hz, h, Real.exp_add, Real.exp_add]
  have h1 := (partition_positive U).ne'
  have h2 := ((gibbs U).partition_pos H t).ne'
  have h3 := (Real.exp_pos c).ne'
  field_simp

variable [Fintype I]

noncomputable def logScore (X : I → Ω → ℕ) (u : I → ℝ) (w : Ω) : ℝ :=
  ∑ i, u i * X i w

noncomputable def productLaw (X : I → Ω → ℕ) (u : I → ℝ) := gibbs (logScore X u)

def AntiCorrelated (X : I → Ω → ℕ) : Prop :=
  ∀ (u : I → ℝ) i j, i ≠ j → (productLaw X u).cov
    (fun w => (X i w : ℝ)) (fun w => (X j w : ℝ)) ≤ 0

omit [Fintype Ω] [Nonempty Ω] in
private theorem log_gap_height (X : I → Ω → ℕ) (K : ℕ)
    (hK : ∀ w, ∑ i, X i w = K) (u v : I → ℝ)
    (T : Finset ℝ) (a : ℝ) (d : ℝ → ℝ)
    (hb : ∀ i, v i - u i = a + ∑ c ∈ T, if c ≤ v i - u i then d c else 0)
    (w : Ω) :
    logScore X v w = logScore X u w +
      height (fun j : ↥T => prefixCount X (univ.filter fun i => j.val ≤ v i - u i))
        (fun j => d j.val) w + a * K := by
  have hs : (∑ i, (v i - u i) * X i w) = logScore X v w - logScore X u w := by
    simp only [sub_mul, sum_sub_distrib, logScore]
  have hsum : (∑ i, (X i w : ℝ)) = K := by
    rw [← Nat.cast_sum, hK]
  rw [add_assoc]
  apply sub_eq_iff_eq_add'.mp
  rw [← hs]
  have hs2 := sum_congr (s₁ := univ) rfl (fun (i : I) _ => congrArg (fun z : ℝ => z * X i w) (hb i))
  rw [hs2]
  simp only [add_mul, sum_mul, sum_add_distrib, ← mul_sum, hsum]
  rw [sum_comm, add_comm]
  unfold height prefixCount
  rw [sum_coe_sort T (fun j => d j * ((∑ i ∈ univ.filter (fun i => j ≤ v i - u i),
    X i w : ℕ) : ℝ))]
  simp only [Nat.cast_sum, sum_filter, mul_sum, ite_mul, apply_ite Nat.cast, Nat.cast_zero, mul_ite, zero_mul, mul_zero]

/-- The m−1 Lipschitz estimate for arbitrary log-weight vectors. The
hypothesis on the family is exactly negative pair covariance for distinct
labels at every choice of the weights. There is no assumption about the
ordering of those weights, and ties are allowed. -/
theorem product_variation [Nonempty I] (X : I → Ω → ℕ) (K : ℕ)
    (hK : ∀ w, ∑ i, X i w = K) (hcov : AntiCorrelated X) (u v : I → ℝ) :
    (productLaw X v).tv (productLaw X u) ≤
    ((Fintype.card I - 1 : ℕ) : ℝ) / 2 *
      ∑ i, |(productLaw X v).avg (fun w => (X i w : ℝ)) -
           (productLaw X u).avg (fun w => (X i w : ℝ))| := by
  classical
  let s := univ.image (fun i => v i - u i)
  obtain ⟨a, ha, d, hd, hb⟩ := make_gaps s (univ_nonempty.image _)
  let T := s.erase a
  let C := fun j : ↥T => univ.filter fun i => j.val ≤ v i - u i
  let H := height (fun j => prefixCount X (C j)) (fun j => d j.val)
  have hgap (w) : logScore X v w = logScore X u w + H w + a * K :=
    log_gap_height X K hK u v T a d
      (fun i => hb _ (mem_image_of_mem _ (mem_univ i))) w
  have htilt (t : ℝ) :
      (productLaw X u).tilt H t = productLaw X (fun i => u i + t * (v i-u i)) := by
    apply gibbs_tilt _ _ _ (t*(a*K))
    intro w
    have h := hgap w
    unfold logScore at *
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib]
    linarith only [congrArg (fun z => t*z) h]
  have hn : ∀ i j, C i ⊆ C j ∨ C j ⊆ C i := by
    intro i j
    rcases le_total i.val j.val with h | h
    · right
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hk).2⟩
    · left
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hk).2⟩
  have ht : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i j, i ≠ j →
      ((productLaw X u).tilt H t).cov (fun w => (X i w : ℝ)) (fun w => (X j w : ℝ)) ≤ 0 := by
    intro t _
    rw [htilt]
    exact hcov _
  have hv := (productLaw X u).variation_le_marginals X K hK C hn
    (fun j => d j.val) (fun j => hd j.val) ht
  have h1 : (productLaw X u).tilt H 1 = productLaw X v := by
    rw [htilt]
    congr 1
    funext i
    ring
  dsimp only at hv
  rw [h1] at hv
  have hcard : Fintype.card ↥T ≤ Fintype.card I - 1 := by
    rw [Fintype.card_coe, show T = s.erase a from rfl, card_erase_of_mem ha]
    exact Nat.sub_le_sub_right (card_image_le.trans (le_of_eq card_univ)) 1
  apply hv.trans
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num))
    (sum_nonneg fun _ _ => abs_nonneg _)
end Reservations.Exterior.Law

/-! ### Boundary marginals and the target accuracy -/

namespace Reservations.Exterior.Law
open Finset Filter Topology

variable {I Ω : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω]

def feature (X : I → Ω → ℕ) (i : I) (w : Ω) : ℝ := X i w

omit [Fintype I] [Fintype Ω] [Nonempty Ω] in
theorem feature_binary (X : I → Ω → ℕ) (hX : ∀ i w, X i w ≤ 1) (i : I) (w : Ω) :
    feature X i w = 0 ∨ feature X i w = 1 := by
  have h : X i w = 0 ∨ X i w = 1 := by have := hX i w; omega
  rcases h with h | h <;> simp [feature, h]

omit [Fintype Ω] [Nonempty Ω] in
theorem feature_total (X : I → Ω → ℕ) (K : ℕ) (hK : ∀ w, ∑ i, X i w = K)
    (w : Ω) : ∑ i, feature X i w = K := by
  unfold feature
  rw [← Nat.cast_sum, hK]

/-- A sequence of label divisions has a product-law representation. -/
theorem score_is_product (X : I → Ω → ℕ) (α : ℝ) (l : List I) :
    ∃ u : I → ℝ, gibbs (score (feature X) α l) = productLaw X u := by
  classical
  suffices h : ∃ u : I → ℝ, score (feature X) α l = logScore X u by
    obtain ⟨u,he⟩ := h
    exact ⟨u, by rw [he]; rfl⟩
  induction l with
  | nil => exact ⟨fun _ => 0, by funext; simp [score, logScore]⟩
  | cons i l ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨fun j => u j - if i = j then Real.log (1+α) else 0, ?_⟩
    funext w
    rw [score, hu, lowerScore]
    simp [logScore, feature, sub_mul, sum_sub_distrib, ite_mul]

/-- A fixed-size binary feasibility witness gives an arbitrarily good fit. -/
theorem fit_sequence (ref : Law Ω) (X : I → Ω → ℕ) (hX : ∀ i w, X i w ≤ 1)
    (K : ℕ) (hK : ∀ w, ∑ i, X i w = K)
    (hc : Fintype.card Ω ≤ 2 ^ Fintype.card I) (n : ℕ) :
    ∃ u : I → ℝ, ∀ i, (productLaw X u).avg (feature X i) ≤
      ref.avg (feature X i) + 1 / ((n:ℝ)+1) := by
  let α := 1 / ((n:ℝ)+1)
  have ha : 0 < α := by unfold α; positivity
  have ha1 : α ≤ 1 := by
    unfold α
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    simp
  obtain ⟨b,hb⟩ := exists_nat_gt (Fintype.card I * Real.log 2 / (α^2/4))
  rw [div_lt_iff₀ (by positivity : 0 < α^2/4)] at hb
  obtain ⟨l, _, _, hfit, _, _⟩ :=
    ref.fit (feature X) (feature_binary X hX) K (feature_total X K hK) hc α ha ha1 b hb
  obtain ⟨u, hu⟩ := score_is_product X α l
  rw [hu] at hfit
  exact ⟨u,hfit⟩

omit [Nonempty Ω] in
private theorem limit_law (p : ℕ → Law Ω) :
    ∃ q : Law Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ w, Tendsto (fun n => (p (φ n)).mass w) atTop (𝓝 (q.mass w)) := by
  have hI (n : ℕ) : (p n).mass ∈ Set.Icc (0 : Ω → ℝ) 1 := by
    constructor
    · exact (p n).nonneg
    · intro w
      exact (single_le_sum (f := (p n).mass) (fun i _ => (p n).nonneg i)
        (mem_univ w)).trans_eq (p n).normalized
  obtain ⟨q,hq,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hI
  have hl (w : Ω) : Tendsto (fun n => (p (φ n)).mass w) atTop (𝓝 (q w)) :=
    tendsto_pi_nhds.mp hlim w
  have hsum : ∑ w, q w = 1 := by
    have h := tendsto_finsetSum univ (fun i _ => hl i)
    simp only [Law.normalized] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  exact ⟨⟨q,hq.1,hsum⟩,φ,hφ,hl⟩

omit [Nonempty Ω] in
theorem avg_tendsto (p : ℕ → Law Ω) (q : Law Ω)
    (hl : ∀ w, Tendsto (fun n => (p n).mass w) atTop (𝓝 (q.mass w))) (f : Ω → ℝ) :
    Tendsto (fun n => (p n).avg f) atTop (𝓝 (q.avg f)) :=
  tendsto_finsetSum univ (fun i _ => (hl i).mul_const (f i))

/-- A limiting weighted law with the prescribed marginals. The feasible law
may lie on the boundary of the marginal polytope. -/
theorem ideal_product (ref : Law Ω) (X : I → Ω → ℕ) (hX : ∀ i w, X i w ≤ 1)
    (K : ℕ) (hK : ∀ w, ∑ i, X i w = K)
    (hc : Fintype.card Ω ≤ 2 ^ Fintype.card I) :
    ∃ q : Law Ω, (∀ i, q.avg (feature X i) = ref.avg (feature X i)) ∧
      ∃ v : ℕ → I → ℝ, ∀ w, Tendsto (fun n => (productLaw X (v n)).mass w)
        atTop (𝓝 (q.mass w)) := by
  choose u hu using fit_sequence ref X hX K hK hc
  obtain ⟨q,φ,hφ,hl⟩ := limit_law (fun n => productLaw X (u n))
  let v := fun n => u (φ n)
  refine ⟨q, ?_, v, hl⟩
  have hm (i : I) : q.avg (feature X i) ≤ ref.avg (feature X i) := by
    have hz : Tendsto (fun n => (1:ℝ) / ((φ n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hav := avg_tendsto (fun n => productLaw X (v n)) q hl (feature X i)
    have hlim := le_of_tendsto_of_tendsto' hav
      ((tendsto_const_nhds (x := ref.avg (feature X i))).add hz)
      (fun n => hu (φ n) i)
    simpa using hlim
  have heq : ∑ i, q.avg (feature X i) = ∑ i, ref.avg (feature X i) := by
    rw [← q.avg_sum univ (feature X), ← ref.avg_sum univ (feature X),
      funext (feature_total X K hK), avg_const, avg_const]
  exact fun i => (sum_eq_sum_iff_of_le (fun j _ => hm j)).mp heq i (mem_univ _)

/-- The total variation estimate extends continuously to the ideal law.
The only negative-correlation assumption is on finite product laws. -/
theorem variation_to_ideal [Nonempty I] (X : I → Ω → ℕ)
    (K : ℕ) (hK : ∀ w, ∑ i, X i w = K) (hcov : AntiCorrelated X)
    (q : Law Ω) (v : ℕ → I → ℝ)
    (hl : ∀ w, Tendsto (fun n => (productLaw X (v n)).mass w) atTop (𝓝 (q.mass w)))
    (u : I → ℝ) :
    (productLaw X u).tv q ≤ ((Fintype.card I - 1 : ℕ) : ℝ) / 2 *
      ∑ i, |(productLaw X u).avg (feature X i) - q.avg (feature X i)| := by
  let p := productLaw X u
  let r := fun n => productLaw X (v n)
  have htv : Tendsto (fun n => p.tv (r n)) atTop (𝓝 (p.tv q)) :=
    (tendsto_finsetSum univ (fun w _ => ((tendsto_const_nhds
      (x := p.mass w)).sub (hl w)).abs)).div_const 2
  let c : ℝ := ((Fintype.card I - 1 : ℕ) : ℝ) / 2
  have hsum : Tendsto (fun n => c * ∑ i, |p.avg (feature X i) - (r n).avg (feature X i)|)
      atTop (𝓝 (c * ∑ i, |p.avg (feature X i) - q.avg (feature X i)|)) :=
    (tendsto_finsetSum univ fun i _ => ((tendsto_const_nhds (x := p.avg (feature X i))).sub
      (avg_tendsto r q hl (feature X i))).abs).const_mul c
  exact le_of_tendsto_of_tendsto' htv hsum fun n => product_variation X K hK hcov (v n) u

/-- For any fixed-size binary family with negative pair covariances at all
positive edge weights, the ideal law can be approximated by the paper's
single-label divisions. The update history, the bound on each exponent
and the target total variation error are all part of the conclusion. -/
theorem approximate_product [Nonempty I]
    (ref : Law Ω) (X : I → Ω → ℕ) (hX : ∀ i w, X i w ≤ 1)
    (K : ℕ) (hK : ∀ w, ∑ i, X i w = K)
    (hc : Fintype.card Ω ≤ 2 ^ Fintype.card I) (hcov : AntiCorrelated X) :
    ∃ q : Law Ω, (∀ i, q.avg (feature X i) = ref.avg (feature X i)) ∧
      (∃ v : ℕ → I → ℝ, ∀ w, Tendsto (fun n => (productLaw X (v n)).mass w)
        atTop (𝓝 (q.mass w))) ∧
      ∀ (α : ℝ), 0 < α → α ≤ 1 → ∀ b : ℕ,
        (Fintype.card I : ℝ) * Real.log 2 < b * (α^2/4) →
        ∃ l : List I, Valid ref (feature X) α l ∧ l.length < b ∧
          (∀ w, ∃ k : ℕ, k < b ∧ Real.exp (score (feature X) α l w) = ((1+α)⁻¹)^k) ∧
          (gibbs (score (feature X) α l)).tv q ≤ (Fintype.card I : ℝ)^2 * α := by
  obtain ⟨q,hq,v,hl⟩ := ref.ideal_product X hX K hK hc
  refine ⟨q,hq,⟨v,hl⟩, ?_⟩
  intro α ha ha1 b hb
  obtain ⟨l,hv,hlen,_,hl1,hpow⟩ :=
    ref.fit (feature X) (feature_binary X hX) K (feature_total X K hK) hc α ha ha1 b hb
  refine ⟨l,hv,hlen,hpow,?_⟩
  obtain ⟨u,hu⟩ := score_is_product X α l
  rw [hu] at hl1 ⊢
  have ht := variation_to_ideal X K hK hcov q v hl u
  simp_rw [hq] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left hl1 (by positivity)).trans ?_)
  have hm : ((Fintype.card I - 1 : ℕ) : ℝ) ≤ Fintype.card I :=
    Nat.cast_le.mpr (Nat.sub_le _ 1)
  calc
    _ ≤ (Fintype.card I : ℝ) / 2 * (2 * Fintype.card I * α) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm (by norm_num)) (by positivity)
    _ = _ := by ring

/-- Explicit update budget and objective loss for the two exterior comparisons.
The finite branch-selection theorem is existential. It supplies no algorithm
for evaluating constrained tree sums. -/
theorem exterior_accuracy [Nonempty I]
    (ref : Law Ω) (X : I → Ω → ℕ) (hX : ∀ i w, X i w ≤ 1)
    (K : ℕ) (hK : ∀ w, ∑ i, X i w = K)
    (hc : Fintype.card Ω ≤ 2 ^ Fintype.card I) (hcov : AntiCorrelated X)
    (n : ℝ) (hn : 3 ≤ n) (b : ℕ)
    (hb : 4 * (Fintype.card I : ℝ) * (10^14 * n * (Fintype.card I : ℝ)^2)^2 < b) :
    let α := 1 / (10^14 * n * (Fintype.card I : ℝ)^2)
    ∃ q : Law Ω, (∀ i, q.avg (feature X i) = ref.avg (feature X i)) ∧
      ∃ l : List I, Valid ref (feature X) α l ∧ l.length < b ∧
        (∀ w, ∃ k : ℕ, k < b ∧ Real.exp (score (feature X) α l w) = ((1+α)⁻¹)^k) ∧
        (gibbs (score (feature X) α l)).tv q ≤ 1/(10^14*n) ∧
        ∀ f : Ω → ℝ, (∀ w, -(n+1) ≤ f w ∧ f w ≤ n/2) →
          ∃ w, 0 < (gibbs (score (feature X) α l)).mass w ∧ f w < q.avg f + 1/10^13 := by
  let m : ℝ := Fintype.card I
  let D := 10^14 * n * m^2
  have hm : 1 ≤ m := by unfold m; exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hD : 1 ≤ D := by
    unfold D
    have hm2 : 1 ≤ m^2 := by nlinarith only [hm]
    nlinarith only [mul_le_mul hn hm2 (by norm_num) hn0.le]
  have hd : 0 < D := by linarith
  have ha1 : 1 / D ≤ 1 := (div_le_iff₀ hd).mpr (by simpa using hD)
  have hbudget : m * Real.log 2 < b * ((1/D)^2 / 4) := by
    have hlog : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    apply (mul_le_mul_of_nonneg_left hlog hm0.le).trans_lt
    change 4 * m * D^2 < b at hb
    field_simp
    linarith only [hb]
  obtain ⟨q,hq,_,fitq⟩ := ref.approximate_product X hX K hK hc hcov
  obtain ⟨l,hvalid,hlen,hpow,htv⟩ := fitq (1/D) (by positivity) ha1 b hbudget
  have hbound : (gibbs (score (feature X) (1/D) l)).tv q ≤ 1/(10^14*n) := by
    apply htv.trans
    change m^2 * (1/D) ≤ 1/(10^14*n)
    unfold D
    exact le_of_eq (by field_simp)
  exact ⟨q,hq,l,hvalid,hlen,hpow,hbound,
    fun f hf => approximate_sample _ q f n hn hf hbound⟩

end Reservations.Exterior.Law
