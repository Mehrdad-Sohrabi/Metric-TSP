import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Packing homogeneous coefficients for exact interval checks

For t ≥ 0 an interval substitution b = (h + l*t)/(1+t) maps into
(l,h]. A polynomial in t with natural coefficients can be evaluated at
a large integer base to encode all its coefficients in one natural
number. When its value at 1 is below the base, no carry can occur.
We check positive and negative parts separately. All calculations take
place in the Lean kernel.
-/
namespace Reservations.Exterior.Controls
open Polynomial Finset

set_option exponentiation.threshold 20000
set_option maxHeartbeats 1200000

def radix : ℕ := 2^16384

theorem radix_pos : 0 < radix := by unfold radix; positivity

def dominates : ℕ → ℕ → ℕ → Bool
  | 0, _, q => q == 0
  | n+1, p, q => decide (q%radix ≤ p%radix) && dominates n (p/radix) (q/radix)

noncomputable def value (t : ℝ) (p : Polynomial ℕ) := p.eval₂ (Nat.castRingHom ℝ) t

theorem div_spec (p : Polynomial ℕ) (z : ℕ) :
    p.eval z = p.coeff 0 + z*p.divX.eval z := by
  have h := congrArg (eval z) (X_mul_divX_add p)
  simpa [add_comm] using h.symm

theorem div_value (p : Polynomial ℕ) (t : ℝ) :
    value t p = (p.coeff 0:ℝ) + t*value t p.divX := by
  have h := congrArg (eval₂ (Nat.castRingHom ℝ) t) (X_mul_divX_add p)
  simpa [value,add_comm] using h.symm

theorem digit (p : Polynomial ℕ) (h : p.eval 1 < radix) :
    p.eval radix % radix = p.coeff 0 ∧ p.eval radix / radix = p.divX.eval radix ∧
    p.divX.eval 1 < radix := by
  rw [div_spec p 1,one_mul] at h
  have hc : p.coeff 0 < radix := by omega
  rw [div_spec p radix,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt hc,zero_add]
  exact ⟨rfl,rfl,by omega⟩

theorem val_nn (p : Polynomial ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ value t p := by
  rw [value,eval₂_eq_sum_range]
  exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _)

theorem val_zero (p : Polynomial ℕ) (h : p.eval radix = 0) (t : ℝ) :
    value t p = 0 := by
  rw [eval_eq_sum_range] at h
  rw [value,eval₂_eq_sum_range]
  apply sum_eq_zero
  intro i hi
  have q := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)).mp h i hi
  have e := (mul_eq_zero.mp q).resolve_right (pow_ne_zero _ radix_pos.ne')
  simp [e]

theorem dominates_sound (m : ℕ) (p q : Polynomial ℕ) (hp : p.eval 1 < radix)
    (hq : q.eval 1 < radix) (h : dominates m (p.eval radix) (q.eval radix) = true)
    {t : ℝ} (ht : 0 ≤ t) : value t q ≤ value t p := by
  induction m generalizing p q with
  | zero =>
    rw [dominates,beq_iff_eq] at h
    rw [val_zero q h]
    exact val_nn p ht
  | succ m ih =>
    obtain ⟨p0,p1,p2⟩ := digit p hp
    obtain ⟨q0,q1,q2⟩ := digit q hq
    rw [dominates,Bool.and_eq_true,decide_eq_true_eq,p0,q0,p1,q1] at h
    rw [div_value q,div_value p]
    exact add_le_add (Nat.cast_le.mpr h.1) (mul_le_mul_of_nonneg_left
      (ih _ _ p2 q2 h.2) ht)

structure Packed where
  deg : ℕ
  den : ℕ
  pos : ℕ
  neg : ℕ
  bound : ℕ
  ok : Bool

namespace Packed

def frac (a d : ℕ) : Packed := ⟨0,d,a,0,a,decide (0 < d)⟩

def interval (l h d : ℕ) : Packed := ⟨1,d,h+l*radix,0,h+l,decide (0 < d)⟩

def opp (x : Packed) : Packed := ⟨x.deg,x.den,x.neg,x.pos,x.bound,x.ok⟩

def lift (x : Packed) (n d : ℕ) : Packed :=
  let R := d*(1+radix)^n
  ⟨x.deg+n, x.den*d, x.pos*R, x.neg*R, x.bound*(d*2^n), x.ok && decide (0 < d)⟩

def plus (x y : Packed) : Packed :=
  let X := x.lift (y.deg-x.deg) y.den
  let Y := y.lift (x.deg-y.deg) x.den
  ⟨X.deg,X.den,X.pos+Y.pos,X.neg+Y.neg,X.bound+Y.bound,X.ok && Y.ok⟩

def times (x y : Packed) : Packed :=
  ⟨x.deg+y.deg,x.den*y.den,x.pos*y.pos+x.neg*y.neg,x.neg*y.pos+x.pos*y.neg,
    x.bound*y.bound,x.ok && y.ok⟩

def passes (x : Packed) : Bool :=
  x.ok && decide (x.bound < radix) && dominates (x.deg+1) x.pos x.neg

def absPos (x : Packed) : Packed :=
  if passes x then x else ⟨0,1,0,0,0,passes x.opp⟩

instance : Add Packed := ⟨plus⟩
instance : Mul Packed := ⟨times⟩
instance : Neg Packed := ⟨opp⟩
instance : Sub Packed := ⟨fun x y => plus x (opp y)⟩
instance (n : ℕ) : OfNat Packed n := ⟨frac n 1⟩

noncomputable def Den (t : ℝ) (x : Packed) : ℝ := (x.den:ℝ)*(1+t)^x.deg

def Encodes (t : ℝ) (x : Packed) (r : ℝ) : Prop :=
  x.ok = true → 0 < x.den ∧ ∃ p q : Polynomial ℕ,
    p.eval radix = x.pos ∧ q.eval radix = x.neg ∧ p.eval 1+q.eval 1 = x.bound ∧
    value t p - value t q = r*Den t x

variable {t v w : ℝ} {x y : Packed}

theorem Encodes.sound (a : Encodes t x v) (ht : 0 ≤ t) (test : x.passes = true) :
    0 ≤ v := by
  rw [passes,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨hd,p,q,ep,eq,b,e⟩ := a test.1.1
  have k := test.2
  rw [← ep,← eq] at k
  have h := test.1.2
  rw [← b] at h
  have h0 := dominates_sound _ p q (by omega) (by omega) k ht
  have pos : 0 < Den t x := by unfold Den; positivity
  exact nonneg_of_mul_nonneg_left (e ▸ sub_nonneg.mpr h0) pos

theorem frac_spec (t : ℝ) (a d : ℕ) : Encodes t (frac a d) (a/d) := by
  intro h
  simp only [frac,decide_eq_true_eq] at h
  refine ⟨h,C a,0,?_,?_,?_,?_⟩
  · simp [frac]
  · simp [frac]
  · simp [frac]
  · simp [value,Den,frac,div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]

theorem interval_spec {l h d : ℕ} (ht : 0 ≤ t) :
    Encodes t (interval l h d) (((h:ℝ)+l*t)/(d*(1+t))) := by
  intro ok
  simp only [interval,decide_eq_true_eq] at ok
  refine ⟨ok,C h + C l * X,0,?_,?_,?_,?_⟩
  · simp [interval]
  · simp [interval]
  · simp [interval]
  · simp [value,Den,interval,eval₂_mul,div_mul_cancel₀ _ (by positivity : (d:ℝ)*(1+t) ≠ 0)]

theorem Encodes.opp (a : Encodes t x v) : Encodes t x.opp (-v) := by
  intro h
  obtain ⟨hd,p,q,ep,eq,b,e⟩ := a h
  exact ⟨hd,q,p,eq,ep,(add_comm _ _).trans b,by rw [neg_mul,← neg_sub]; exact congrArg Neg.neg e⟩

theorem Encodes.lift (a : Encodes t x v) (n d : ℕ) : Encodes t (x.lift n d) v := by
  intro h
  simp only [Packed.lift,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hd,p,q,ep,eq,b,e⟩ := a h.1
  let z := C d * (1+X:Polynomial ℕ)^n
  refine ⟨Nat.mul_pos hd h.2,p*z,q*z,?_,?_,?_,?_⟩
  · simp [z,Packed.lift,ep]
  · simp [z,Packed.lift,eq]
  · rw [eval_mul,eval_mul (p:=q),← add_mul,b]
    simp [z,Packed.lift]
  · change eval₂ _ _ _ - eval₂ _ _ _ = _
    unfold value at e
    rw [eval₂_mul,eval₂_mul (p:=q),← sub_mul,show _ - _ = _ from e]
    simp only [z,eval₂_mul,eval₂_pow,eval₂_C,eval₂_add,eval₂_one,eval₂_X,
      Den,Packed.lift,Nat.cast_mul,pow_add]
    rw [show (Nat.castRingHom ℝ) d = (d:ℝ) by rfl]
    ring

theorem Encodes.plus (a : Encodes t x v) (b : Encodes t y w) : Encodes t (x+y) (v+w) := by
  let X := x.lift (y.deg-x.deg) y.den
  let Y := y.lift (x.deg-y.deg) x.den
  have e : Den t X = Den t Y := by
    simp only [Den,X,Y,Packed.lift,mul_comm x.den y.den]
    rw [show x.deg+(y.deg-x.deg) = y.deg+(x.deg-y.deg) by omega]
  intro h
  change (X.ok && Y.ok) = true at h
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,p,q,ep,eq,ec,f⟩ := a.lift _ _ hx
  obtain ⟨_,r,s,er,es,ed,g⟩ := b.lift _ _ hy
  refine ⟨hd,p+r,q+s,?_,?_,?_,?_⟩
  · rw [eval_add,ep,er]; rfl
  · rw [eval_add,eq,es]; rfl
  · rw [eval_add,eval_add]
    change _ = X.bound+Y.bound
    rw [← ec,← ed]
    ring
  · change value t _ - value t _ = (v+w)*Den t X
    rw [add_mul,← f, e,← g]
    simp only [value,eval₂_add]
    ring

theorem Encodes.sub (a : Encodes t x v) (b : Encodes t y w) : Encodes t (x-y) (v-w) :=
  sub_eq_add_neg v w ▸ a.plus b.opp

theorem Encodes.times (a : Encodes t x v) (b : Encodes t y w) : Encodes t (x*y) (v*w) := by
  intro h
  change (x.ok && y.ok) = true at h
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,p,q,ep,eq,ec,f⟩ := a hx
  obtain ⟨he,r,s,er,es,ed,g⟩ := b hy
  refine ⟨Nat.mul_pos hd he,p*r+q*s,q*r+p*s,?_,?_,?_,?_⟩
  · rw [eval_add,eval_mul,eval_mul,ep,er,eq,es]; rfl
  · rw [eval_add,eval_mul,eval_mul,eq,er,ep,es]; rfl
  · simp only [eval_add,eval_mul]
    change _ = x.bound*y.bound
    rw [← ec,← ed]
    ring
  · have he : Den t (x*y) = Den t x * Den t y := by
      change Den t (Packed.times x y) = _
      simp only [Den,Packed.times,Nat.cast_mul,pow_add]
      ring
    rw [he,show v*w*(Den t x*Den t y) = (v*Den t x)*(w*Den t y) by ring,← f,← g]
    simp only [value,eval₂_add,eval₂_mul]
    ring

theorem Encodes.absPos (a : Encodes t x v) (ht : 0 ≤ t) :
    Encodes t x.absPos (max 0 v) := by
  unfold Packed.absPos
  split
  · rename_i h
    rw [max_eq_right (a.sound ht h)]
    exact a
  · intro h
    have h0 := a.opp.sound ht h
    rw [max_eq_left (by linarith)]
    exact ⟨Nat.zero_lt_one,0,0,by simp,by simp,by simp,by simp [value]⟩

end Packed
end Reservations.Exterior.Controls
