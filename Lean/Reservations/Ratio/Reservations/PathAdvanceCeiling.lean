import Reservations.Constants
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# §6.7. Using both component bounds at the same height

At a disconnected level let r be the rank, x the number of marks
present, a = t-p-2k and u = k-1. The two exit bounds give x-2r ≤ a
and x-r ≤ a+u. Weighting these by 0.736 and 0.514 bounds the charge
independently of the total number of marks.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
set_option maxHeartbeats 3000000

def jointFee (t m p k : ℕ) : ℝ :=
  max (1.25*((t:ℝ)-p-2*k)+0.514*((k:ℝ)-1)) (1.25*(m:ℝ)-1.986*((p:ℝ)+k-1))

theorem joint_layer {t m p k x b : ℕ} {w : ℝ}
    (hw : w = 1.15400023) (hx : x ≤ m) (hm : m ≤ t)
    (hs : b+1 ≤ max 2 (t-x)) (he : b ≤ 1 ∨ 2*b ≤ t-x+p) (hr : b ≤ k+p) :
    1.25*(x:ℝ) ≤ 0.832*(((k:ℤ)+p-b:ℤ):ℝ) + w*(((k:ℤ)+p-b:ℤ):ℝ) +
      jointFee t m p k := by
  have hb : (b:ℝ) ≤ k+(p:ℝ) := by exact_mod_cast hr
  have hx' : (x:ℝ) ≤ m := by exact_mod_cast hx
  rw [hw,jointFee]
  push_cast
  by_cases h : b ≤ 1
  · refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
    have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [hb,hb',hx']
  refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
  have ht : (b:ℝ)+1+x ≤ (t:ℝ) := by exact_mod_cast (by omega : b+1+x ≤ t)
  have h₂ : 2*(b:ℝ)+x ≤ (t:ℝ)+p := by exact_mod_cast (by omega : 2*b+x ≤ t+p)
  linarith only [ht,h₂,hb]

/-- The weight of every positive residual on at least five terminals is at
most 0.300 per isolate. Both branches keep the deductions for spare
terminals, components, cycles and contacts. -/
theorem joint_bound {t m p k F z L Q s : ℕ} {g : ℝ}
    (hk : 1 ≤ k) (hp : 2 ≤ p) (ht : p+2*k ≤ t) (many : 5 ≤ t) (hm : m ≤ t)
    (hL : L ≤ t-p-2*k+s) (hQ : Q ≤ L)
    (joint : F+s ≤ z+2*(t-p-2*k)+4*(k-1)+2*p)
    (mid : g + 0.160*(p:ℝ)+1.160*((t:ℝ)-p-2*k)+1.204*((k:ℝ)-1)+0.218*(z:ℝ) ≤
      0.209*(F:ℝ)+(Column.ell:ℝ)*jointFee t m p k+0.096*(Q:ℝ)+0.044*(L:ℝ)) :
    g ≤ 0.300*(p:ℝ) ∧
      g + 0.237*((t:ℝ)-p-2*k)+0.217*((k:ℝ)-1)+0.009*(z:ℝ)+0.069*(s:ℝ) ≤
        max (0.258*(p:ℝ)) (0.0432*(p:ℝ)+0.730) := by
  have ha : (↑(t-p-2*k:ℕ):ℝ) = t-(p:ℝ)-2*k := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hu : (↑(k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub hk,Nat.cast_one]
  have hi : (F:ℝ)+s ≤ z+2*(↑(t-p-2*k:ℕ):ℝ)+4*(↑(k-1:ℕ):ℝ)+2*p :=
    by exact_mod_cast joint
  have hl : (L:ℝ) ≤ (↑(t-p-2*k:ℕ):ℝ)+s := by exact_mod_cast hL
  have hq : (Q:ℝ) ≤ L := by exact_mod_cast hQ
  rw [ha,hu] at hi
  rw [ha] at hl
  have mk : (m:ℝ) ≤ t := by exact_mod_cast hm
  have nn : 0 ≤ (t:ℝ)-p-2*k := by rw [← ha]; exact Nat.cast_nonneg _
  have nu : 0 ≤ (k:ℝ)-1 := by rw [← hu]; exact Nat.cast_nonneg _
  have np : (2:ℝ) ≤ p := by exact_mod_cast hp
  have nz := Nat.cast_nonneg (α:=ℝ) z
  have ns := Nat.cast_nonneg (α:=ℝ) s
  rw [jointFee,mul_max_of_nonneg _ _ (by norm_num [Column.ell] : 0 ≤ (Column.ell:ℝ))] at mid
  rcases le_total ((Column.ell:ℝ)*(1.25*((t:ℝ)-p-2*k)+0.514*((k:ℝ)-1)))
      ((Column.ell:ℝ)*(1.25*(m:ℝ)-1.986*((p:ℝ)+k-1))) with h|h
  · rw [max_eq_right h] at mid
    norm_num [Column.ell] at mid
    have bound : g + 0.237*((t:ℝ)-p-2*k)+0.2178*((k:ℝ)-1)+0.009*(z:ℝ)+0.069*(s:ℝ) ≤
        0.0432*(p:ℝ)+0.730 := by
      linarith only [hi,hl,hq,mid,mk,nn,nu,np]
    refine ⟨?_,le_trans ?_ (le_max_right _ _)⟩
    · by_cases h₂ : p = 2
      · have one : (1:ℝ) ≤ (t:ℝ)-p-2*k+((k:ℝ)-1) := by
          rw [← ha,← hu]
          exact_mod_cast (by omega : 1 ≤ t-p-2*k+(k-1))
        linarith only [bound,np,nn,nu,one,nz,ns]
      have three : (3:ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
      linarith only [bound,three,nn,nu,nz,ns]
    linarith only [bound,nu]
  rw [max_eq_left h] at mid
  norm_num [Column.ell] at mid
  refine ⟨?_,le_trans ?_ (le_max_left _ _)⟩ <;>
    linarith only [hi,hl,hq,mid,nn,nu,np,nz,ns]

/-- An odd terminal count rules out a fully marked block. For five or
more terminals this absorbs the constant in the spanning branch, using
only spare terminals and additional heavy components. -/
theorem joint_rate {t m p k : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) (ht : p+2*k ≤ t)
    (many : 5 ≤ t) (hm : m ≤ t) (odd : t % 2 = 1 → m < t) :
    (Column.ell:ℝ)*jointFee t m p k ≤
      0.667*((t:ℝ)-p-2*k)+0.453*((k:ℝ)-1) := by
  have nn : 0 ≤ (t:ℝ)-p-2*k := sub_nonneg.mpr
    (le_sub_iff_add_le.mpr (by exact_mod_cast (by omega : 2*k+p ≤ t)))
  have nu : (1:ℝ) ≤ k := by exact_mod_cast hk
  have key : 730 ≤ 214*(p:ℝ)+302*((t:ℝ)-p-2*k)+302*((k:ℝ)-1)+364*((t:ℝ)-m) := by
    have key' : 730 ≤ 214*p+302*(t-p-2*k)+302*(k-1)+364*(t-m) := by
      by_cases high : 4 ≤ p
      · omega
      by_cases more : 1 ≤ k-1
      · omega
      by_cases spare : 1 ≤ t-p-2*k
      · omega
      have five : t = 5 := by omega
      have low := odd (by rw [five])
      omega
    have h : (730:ℝ) ≤ 214*p+302*(↑(t-p-2*k:ℕ):ℝ)+302*(↑(k-1:ℕ):ℝ)+364*(↑(t-m:ℕ):ℝ) :=
      by exact_mod_cast key'
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub hk,Nat.cast_sub hm] at h
    push_cast at h
    exact h
  have np := Nat.cast_nonneg (α:=ℝ) p
  have nm : (m:ℝ) ≤ t := by exact_mod_cast hm
  rw [jointFee,mul_max_of_nonneg _ _ (by norm_num [Column.ell] : 0 ≤ (Column.ell:ℝ))]
  apply max_le <;> norm_num [Column.ell] <;> linarith only [nn,nu,np,nm,key]

/-- Charging both an isolate and a failed test to distinct forest edges
gives a bound per edge of a block basis. -/
theorem joint_rank_bound {t m p k F z L Q s : ℕ} {g : ℝ}
    (hk : 1 ≤ k) (hp : 2 ≤ p) (ht : p+2*k ≤ t) (many : 5 ≤ t)
    (hm : m ≤ t) (odd : t % 2 = 1 → m < t)
    (hL : L ≤ t-p-2*k+s) (hQ : Q ≤ 2*(t-p-2*k))
    (joint : F+s ≤ z+2*(t-p-2*k)+4*(k-1)+2*p)
    (mid : g + 0.160*(p:ℝ)+1.160*((t:ℝ)-p-2*k)+1.204*((k:ℝ)-1)+0.218*(z:ℝ) ≤
      0.209*(F:ℝ)+(Column.ell:ℝ)*jointFee t m p k+0.096*(Q:ℝ)+0.044*(L:ℝ)) :
    g ≤ 0.086*((p:ℝ)+F) := by
  have ha : (↑(t-p-2*k:ℕ):ℝ) = t-(p:ℝ)-2*k := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hu : (↑(k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub hk,Nat.cast_one]
  have hi : (F:ℝ)+s ≤ z+2*(↑(t-p-2*k:ℕ):ℝ)+4*(↑(k-1:ℕ):ℝ)+2*p :=
    by exact_mod_cast joint
  have hl : (L:ℝ) ≤ (↑(t-p-2*k:ℕ):ℝ)+s := by exact_mod_cast hL
  have hq : (Q:ℝ) ≤ 2*(↑(t-p-2*k:ℕ):ℝ) := by exact_mod_cast hQ
  rw [ha,hu] at hi
  rw [ha] at hl hq
  have nn : 0 ≤ (t:ℝ)-p-2*k := by rw [← ha]; exact Nat.cast_nonneg _
  have nu : 0 ≤ (k:ℝ)-1 := by rw [← hu]; exact Nat.cast_nonneg _
  linarith only [hi,hl,hq,mid,nn,nu,Nat.cast_nonneg (α:=ℝ) z,
    Nat.cast_nonneg (α:=ℝ) s,joint_rate hk hp ht many hm odd]

/-- In the nonspanning case there is no charge for marking a terminal.
In the spanning case a positive additional charge requires that every
terminal is marked and that there are at most three isolates. -/
def specialFee (t m p : ℕ) := if m=t then 730-214*p else 0

def failureTest (t m p k z F : ℕ) : Prop :=
  160*p+559*(t-p-2*k)+1009*(k-1)+174*z < 209*F+specialFee t m p

theorem fee_special {t m p k : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) (ht : p+2*k ≤ t)
    (hm : m ≤ t) :
    1000*(Column.ell:ℝ)*jointFee t m p k ≤
      365*((t:ℝ)-p-2*k)+151*((k:ℝ)-1)+(specialFee t m p:ℝ) := by
  have nn : 0 ≤ (t:ℝ)-p-2*k := sub_nonneg.mpr
    (le_sub_iff_add_le.mpr (by exact_mod_cast (by omega : 2*k+p ≤ t)))
  have nu : (1:ℝ) ≤ k := by exact_mod_cast hk
  have key : 730 ≤ 214*(p:ℝ)+364*((t:ℝ)-m)+(specialFee t m p:ℝ) := by
    have kk : 730 ≤ 214*p+364*(t-m)+specialFee t m p := by
      unfold specialFee
      split <;> omega
    have cc : (730:ℝ) ≤ 214*p+364*(↑(t-m:ℕ):ℝ)+(specialFee t m p:ℝ) := by exact_mod_cast kk
    rw [Nat.cast_sub hm] at cc
    exact cc
  have np := Nat.cast_nonneg (α:=ℝ) p
  have nm : (m:ℝ) ≤ t := by exact_mod_cast hm
  rw [jointFee,mul_max_of_nonneg _ _ (by norm_num [Column.ell] : 0 ≤ 1000*(Column.ell:ℝ))]
  apply max_le <;> norm_num [Column.ell] <;>
    linarith only [nn,nu,np,nm,key,Nat.cast_nonneg (α:=ℝ) (specialFee t m p)]

theorem failure_test {t m p k F z L Q : ℕ} {g : ℝ}
    (hk : 1 ≤ k) (hp : 2 ≤ p) (ht : p+2*k ≤ t) (hm : m ≤ t)
    (hL : L ≤ t-p-2*k+k) (hQ : Q ≤ 2*(t-p-2*k)) (hzero : z=0 → L=0) (pos : 0 < g)
    (mid : g + 0.160*(p:ℝ)+1.160*((t:ℝ)-p-2*k)+1.204*((k:ℝ)-1)+0.218*(z:ℝ) ≤
      0.209*(F:ℝ)+(Column.ell:ℝ)*jointFee t m p k+0.096*(Q:ℝ)+0.044*(L:ℝ)) :
    failureTest t m p k z F := by
  have ha : (↑(t-p-2*k:ℕ):ℝ) = t-(p:ℝ)-2*k := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hu : (↑(k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub hk,Nat.cast_one]
  have hl : (L:ℝ) ≤ (↑(t-p-2*k:ℕ):ℝ)+(↑(k-1:ℕ):ℝ)+z :=
    by exact_mod_cast (by omega : L ≤ t-p-2*k+(k-1)+z)
  have hq : (Q:ℝ) ≤ 2*(↑(t-p-2*k:ℕ):ℝ) := by exact_mod_cast hQ
  have hn : 160*(p:ℝ)+559*(↑(t-p-2*k:ℕ):ℝ)+1009*(↑(k-1:ℕ):ℝ)+174*z <
      209*(F:ℝ)+(specialFee t m p:ℝ) := by
    rw [ha,hu] at hl ⊢
    rw [ha] at hq
    linarith only [fee_special hk hp ht hm,hl,hq,mid,pos]
  unfold failureTest
  exact_mod_cast hn

theorem failureTest.small {t m p k z F : ℕ}
    (test : failureTest t m p k z F) (hk : 1 ≤ k) (hp : 2 ≤ p)
    (ht : p+2*k ≤ t) (many : 5 ≤ t) (odd : t % 2 = 1 → m < t) :
    3 ≤ F ∧ (F ≤ 4 → t = p+2 ∧ 3 ≤ p ∧ p ≤ 5 ∧ k = 1) ∧
      (F = 3 → p = 3 ∧ t = 5 ∧ z = 0) := by
  unfold failureTest specialFee at test
  have parity : t = 5 → m < t := fun eq => odd (by rw [eq])
  split at test
  · by_cases eq : p = 2
    · by_cases single : k = 1 <;> omega
    by_cases three : p = 3
    · by_cases single : k = 1 <;> omega
    have no : 730-214*p=0 := by omega
    rw [no] at test
    omega
  omega

theorem few_cases {p m F : ℕ} (lo : 3 ≤ p) (hi : p ≤ 5) (more : F ≤ 4)
    (small : F < 4 → p = 3) (total : m ≤ p+2) (odd : p = 3 ∨ p = 5 → m < p+2)
    (plain : m = 0 → 4 ≤ F ∧ p = 3)
    (low : m ≤ p → 160*p+158*m < 209*F)
    (high : p ≤ m → 3*m ≤ 4*p → 228*p < 209*F) :
    4 ≤ F ∧ (p=3 ∧ m ≤ 4 ∧ m ≠ 3 ∨ p=4 ∧ (m=1 ∨ m=6)) := by
  rcases (by omega : p = 3 ∨ p = 4 ∨ p = 5) with h3|h4|h5
  · have := odd (.inl h3)
    omega
  · omega
  have := odd (.inr h5)
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.joint_bound

#print axioms Reservations.Bands.Region.Schedule.joint_rank_bound

#print axioms Reservations.Bands.Region.Schedule.failureTest.small

#print axioms Reservations.Bands.Region.Schedule.few_cases
