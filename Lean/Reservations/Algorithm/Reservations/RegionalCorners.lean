import Reservations.RegionalBounds

/-!
# Translating the grid goals to real-valued lower bounds

The pieces multiplied by 0.9661 or 0.985 are separate from the
two-pole estimates. The latter get the extra seven-position increment.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Expr
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def bStar : ℝ := 7317121539257/12682878460743
def splitWeight : ℝ :=
  1202888934621623731283283882991759979/1516524175177745543105375693643784521

def τ (z : ℝ) := min z ((1-z)*bStar)
def ω (m : Mode) (z : ℝ) :=
  if m = .mixed then splitWeight*τ z+(1-splitWeight)*min z (1-z) else τ z
def extra (z : ℝ) := 2.35*z*max 0 (0.356-z)
def Ω (m : Mode) (z : ℝ) := match m with
  | .mixed => ω m z
  | .first => τ z+extra z
  | _ => τ z+extra z-(z-τ z)/2

def chargeJ (m : Mode) (z : ℝ) := if m = .mixed then z-ω m z else 0
def chargeL (m : Mode) (z : ℝ) :=
  if m = .mixed then if z ≤ 0.45 then 0 else if z < 0.86 then (0.026:ℝ) else 0 else 0
def price (m : Mode) (z x : ℝ) :=
  Ω m z-(φ-1/2)*x-chargeJ m z*max 0 (x-pivot)-chargeL m z*max 0 (2*x-0.33)

def capPrice (m : Mode) (z : ℝ) :=
  if m = .mixed then if z < 0.70 then 0 else if z ≤ 0.745 then (0.0005:ℝ)
    else if z ≤ 0.934 then 0.00001 else 0 else 0

def factor (m : Mode) (z : ℝ) :=
  if m = .mixed then if z ≤ 0.335 then 1 else if z < 0.50 then (0.9661:ℝ)
    else if z ≤ 0.53 then 0.985 else 1 else 1

def addOn (z x : ℝ) :=
  let a := (1+α z)*(1-z)
  let r := 1-z+x
  3/4*cr .mixed*z*δ*0.160*(if z ≤ 0.45 then a-4*ρ*r-0.736001
    else (a-ρ-0.736)*(1-r))/7

def demand (m : Mode) (two : Bool) (z x : ℝ) :=
  if two then price m z x+capPrice m z*x-addOn z x
  else factor m z*price m z x+capPrice m z*x
def applies (m : Mode) (two : Bool) (z : ℝ) :=
  two = true → m = .mixed ∧ 0.335 < z ∧ z < 0.50

@[simp] theorem val_half (x y : Expr) (z : ℝ) :
    (beforeHalf x y).val z = if z < ((500:ℕ):ℝ)/1000 then x.val z else y.val z := rfl
@[simp] theorem val_seventy (x y : Expr) (z : ℝ) :
    (before70 x y).val z = if z < ((700:ℕ):ℝ)/1000 then x.val z else y.val z := rfl
@[simp] theorem val_eighty (x y : Expr) (z : ℝ) :
    (before86 x y).val z = if z < ((860:ℕ):ℝ)/1000 then x.val z else y.val z := rfl

theorem clip_eq (a b : ℝ) : a-max 0 (a-b) = min a b := by
  rcases le_total a b with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),min_eq_left h,sub_zero]
  · rw [max_eq_right (sub_nonneg.mpr h),min_eq_right h]
    ring

@[simp] theorem val_star (z : ℝ) : rStar.val z = bStar := by norm_num [rStar,bStar]
@[simp] theorem val_q (z : ℝ) : qPart.val z = splitWeight := by norm_num [qPart,splitWeight]
@[simp] theorem val_g (z : ℝ) : gPart.val z = 1-splitWeight := by norm_num [gPart,splitWeight]

@[simp] theorem val_tau (z : ℝ) : tau.val z = τ z := by
  simp [tau,τ,clip_eq]

@[simp] theorem val_omega (m : Mode) (z : ℝ) : (omega m).val z = ω m z := by
  unfold omega ω
  split <;> simp [clip_eq]

@[simp] theorem val_bonus (z : ℝ) : bonus.val z = extra z := by
  norm_num [bonus,extra]

@[simp] theorem val_goal (m : Mode) (z : ℝ) : (goal m).val z = Ω m z := by
  cases m <;> simp [goal,Ω] <;> ring

@[simp] theorem val_J (m : Mode) (x : Expr) (z : ℝ) :
    (J m x).val z = chargeJ m z*max 0 (x.val z-pivot) := by
  unfold J chargeJ
  split <;> simp

@[simp] theorem val_toll (m : Mode) (x : Expr) (z : ℝ) :
    (toll m x).val z = chargeL m z*max 0 (2*x.val z-0.33) := by
  unfold toll chargeL
  split <;> norm_num

@[simp] theorem val_cap (m : Mode) (x : Expr) (z : ℝ) :
    (cap m x).val z = capPrice m z*x.val z := by
  unfold cap capPrice
  split <;> norm_num

@[simp] theorem val_target (m : Mode) (x : Expr) (z : ℝ) :
    (target m x).val z = price m z (x.val z) := by
  norm_num [target,price]

@[simp] theorem val_ordinary (m : Mode) (x : Expr) (z : ℝ) :
    (ordinary m x).val z = factor m z*price m z (x.val z) := by
  unfold ordinary factor
  split <;> norm_num

@[simp] theorem val_increment (x : Expr) (z : ℝ) :
    (increment x).val z = addOn z (x.val z) := by
  have h : C0.val z = cr .mixed := val_cr .mixed z
  norm_num [increment,addOn,h]
  split_ifs <;> ring

theorem at_corner {m : Mode} {j : ℕ} {x : Expr} (hx : Corner m x)
    (hj : 1 ≤ j) (hj' : j ≤ 8) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    {two : Bool} (h : applies m two z) :
    demand m two z (x.val z) ≤ bound m j z (x.val z) := by
  obtain ⟨o,p⟩ := checked_corner hx hj hj' hz hz'
  cases two with
  | false =>
    simp only [gap,val_sub,val_gross,val_cap,val_ordinary] at o
    simp only [demand,Bool.false_eq_true,ite_false]
    linarith only [o]
  | true =>
    obtain ⟨rfl,a,d⟩ := h rfl
    specialize p rfl
    have ha : ¬ z ≤ ((335:ℕ):ℝ)/1000 := by push_cast; linarith only [a]
    have hd : z < ((500:ℕ):ℝ)/1000 := by push_cast; linarith only [d]
    simp only [poles,val_upper,val_half,ite_eq_right ha,ite_eq_left hd,val_sub,
      val_add,val_increment,val_gross,val_cap,val_target] at p
    simp only [demand,ite_true]
    linarith only [p]

end Reservations.Exterior.Controls.Region
