import Reservations.ControlMixed
import Reservations.ControlFirst
import Reservations.ControlLow
import Reservations.ControlHigh
import Reservations.HighShare

/-!
# The eight regional comparisons at the breakpoints in X
-/
noncomputable section
namespace Reservations.Exterior.Controls
open Expr

@[simp] theorem val_arg (b : ℝ) : arg.val b = b := rfl
@[simp] theorem val_const (a d : ℕ) (b : ℝ) : (Expr.const a d).val b = (a:ℝ)/d := rfl
@[simp] theorem val_two (b : ℝ) : (2:Expr).val b = 2 := by change ((2:ℕ):ℝ)/↑(1:ℕ) = _; norm_num
@[simp] theorem val_four (b : ℝ) : (4:Expr).val b = 4 := by change ((4:ℕ):ℝ)/↑(1:ℕ) = _; norm_num
@[simp] theorem val_expr_zero (b : ℝ) : (0:Expr).val b = 0 := by change ((0:ℕ):ℝ)/↑(1:ℕ) = _; simp
@[simp] theorem val_expr_one (b : ℝ) : (1:Expr).val b = 1 := by change ((1:ℕ):ℝ)/↑(1:ℕ) = _; simp
@[simp] theorem val_mul (x y : Expr) (b : ℝ) : (x*y).val b = x.val b*y.val b := rfl
@[simp] theorem val_add (x y : Expr) (b : ℝ) : (x+y).val b = x.val b+y.val b := rfl
@[simp] theorem val_sub (x y : Expr) (b : ℝ) : (x-y).val b = x.val b-y.val b := rfl
@[simp] theorem val_neg (x : Expr) (b : ℝ) : (-x).val b = -x.val b := rfl
@[simp] theorem val_pos (x : Expr) (b : ℝ) : x.pos.val b = max 0 (x.val b) := rfl
@[simp] theorem val_upper (j : ℕ) (x y : Expr) (b : ℝ) :
    (byUpper j x y).val b = if b ≤ (j:ℝ)/1000 then x.val b else y.val b := by
  rfl
@[simp] theorem val_strict (j : ℕ) (hj : special j) (x y : Expr) (b : ℝ) :
    (byStrict j hj x y).val b = if b < (j:ℝ)/1000 then x.val b else y.val b := rfl

namespace Region
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem checked (m : Mode) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8) :
    tests m j = true := by
  cases m
  · exact mixed_checked j hj hj'
  · exact first_checked j hj hj'
  · exact low_checked j hj hj'
  · exact high_checked j hj hj'

inductive Corner (m : Mode) : Expr → Prop where
  | left : Corner m 0
  | right : Corner m (Xmax m)
  | middle (h : m = .mixed) : Corner m X0
  | early (h : m = .mixed) : Corner m (f 165 1000)

theorem checked_corner {m : Mode} {j : ℕ} {x : Expr} (hx : Corner m x)
    (hj : 1 ≤ j) (hj' : j ≤ 8) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    0 ≤ (gap m j x).val z ∧ (m = .mixed → 0 ≤ (poles j x).val z) := by
  have tt := checked m j hj hj'
  unfold tests at tt
  obtain ⟨q,c,h⟩ := grid_spec tt hz hz'
  simp only [Bool.and_eq_true] at h
  have a : check m j x q = true := by
    cases hx with
    | left => exact h.1.1
    | right => exact h.1.2
    | middle t =>
      rw [ite_eq_left t,Bool.and_eq_true] at h
      exact h.2.1
    | early t =>
      rw [ite_eq_left t,Bool.and_eq_true] at h
      exact h.2.2
  rw [check,Bool.and_eq_true] at a
  refine ⟨sound c a.1,?_⟩
  intro t
  rw [ite_eq_left t] at a
  exact sound c a.2

def Λ : ℝ := 20000000000000/32682878460743
def ρ : ℝ := 3624384842163/50000000000000
def δ : ℝ := 4999999/5000000
def φ : ℝ := 6115454222321/10000000000000
def pivot : ℝ := 791146536366045348533199953/2795573349379928000000000000
def α (z : ℝ) := min 1 (Λ*(2-z))
def maxX : Mode → ℝ
  | .mixed => 2731998735283/8000000000000
  | .first => 2/3
  | _ => 7/6

def cr : Mode → ℝ
  | .mixed => 214475316094609/20000000000000
  | .high => 1222648223911821/100000000000000
  | _ => 69490383764799/6250000000000

@[simp] theorem val_b (z : ℝ) : b.val z = z := rfl
@[simp] theorem val_w (z : ℝ) : w.val z = 1-z := by simp [w]
@[simp] theorem val_lam (z : ℝ) : lam.val z = Λ := by norm_num [lam,f,Λ]
@[simp] theorem val_rho (z : ℝ) : rho.val z = ρ := by norm_num [rho,f,ρ]
@[simp] theorem val_portion (z : ℝ) : portion.val z = δ := by norm_num [portion,f,δ]
@[simp] theorem val_phi (z : ℝ) : phi.val z = φ := by norm_num [phi,f,φ]
@[simp] theorem val_eps (z : ℝ) : eps.val z = ρ/1000000 := by norm_num [eps,f,ρ]
@[simp] theorem val_pivot (z : ℝ) : X0.val z = pivot := by norm_num [X0,f,pivot]
@[simp] theorem val_xmax (m : Mode) (z : ℝ) : (Xmax m).val z = maxX m := by
  cases m <;> norm_num [Xmax,maxX,f]
@[simp] theorem val_cr (m : Mode) (z : ℝ) : (rate m).val z = cr m := by
  cases m <;> norm_num [rate,C0,CH,CB,cr,f]
@[simp] theorem val_f (l h : ℕ) (z : ℝ) : (f l h).val z = (l:ℝ)/h := rfl

@[simp] theorem val_alpha (z : ℝ) : alpha.val z = α z := by
  simp only [alpha,val_sub,val_expr_one,val_pos,val_mul,val_lam,val_b,α]
  norm_num
  rcases le_total 1 (Λ*(2-z)) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_zero]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    ring

def points (m : Mode) (z : ℝ) :=
  Score.score (1-z) ρ (α z) ((U m).val z) ((V m).val z) δ ((bar m).val z)

def bound (m : Mode) (j : ℕ) (z x : ℝ) :=
  cr m*z*(if z ≤ 0.934 then Score.estimate (points m z) (1-z+x) j else
    3/4*Score.highBound (1-z) (1-z+x) x Λ ((U m).val z) ((Vplus m).val z) δ ((bar m).val z))

@[simp] theorem val_score (m : Mode) (j : ℕ) (z : ℝ) : (score m j).val z = points m z j := by
  unfold score old new points Score.score Score.z7 Score.z9 Score.g
  split <;> norm_num <;> ring

@[simp] theorem val_loss (m : Mode) (j : ℕ) (z : ℝ) :
    (loss m j).val z = Score.slope (points m z) j := by
  simp [loss,Score.slope,div_eq_mul_inv]

@[simp] theorem val_estimate (m : Mode) (j : ℕ) (x : Expr) (z : ℝ) :
    (estimate m j x).val z = Score.estimate (points m z) (1-z+x.val z) j := by
  norm_num [estimate,Score.estimate,Trials.line]

@[simp] theorem val_strong (m : Mode) (x : Expr) (z : ℝ) :
    (strong m x).val z =
      3/4*Score.highBound (1-z) (1-z+x.val z) (x.val z) Λ ((U m).val z)
        ((Vplus m).val z) δ ((bar m).val z) := by
  norm_num [strong,Score.highBound]
  ring

@[simp] theorem val_gross (m : Mode) (j : ℕ) (x : Expr) (z : ℝ) :
    (gross m j x).val z = bound m j z (x.val z) := by
  norm_num [gross,bound]

end Region
end Reservations.Exterior.Controls
