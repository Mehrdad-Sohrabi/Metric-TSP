import Reservations.PathSelectedEdits
import Reservations.PathInactiveStar

/-!
# Section 6.5, arithmetic for extending a marked star

The starter star supplies its full incidence estimate. In a six-or-more
mark block there are at least m−4 further direct edges. Four and five
marks need at most one or two additional direct edges. The lone
four-terminal, three-mark case uses its high-neighbor increment.
-/
noncomputable section
namespace Reservations.Paths.Price.Inactive
open Column
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

theorem peak {m : ℕ} (hm : 1 ≤ m) {x d : ℝ} (hd : 0 ≤ d)
    (hx : (R:ℝ)*x+(R:ℝ)/(2*theta)*d ≤ lp) :
    (m:ℝ)*((R:ℝ)*x) - (theta:ℝ)*x + d ≤ ((m:ℝ)-theta/R)*lp := by
  have hp := Direct.theta_pos
  have hr := Global.r_pos
  have hq : 3*(theta:ℝ) ≤ R :=
    by exact_mod_cast (by decide +kernel : 3*theta ≤ R)
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 ≤ (m:ℝ)-theta/R :=
    sub_nonneg.mpr (((div_le_one hr).mpr (by linarith only [hq,hp])).trans h₁)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx hs)
  have hb := mul_le_mul_of_nonneg_right h₁ hr.le
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (by linarith only [hb,hq] :
    3*(theta:ℝ) ≤ (m:ℝ)*R) hd]

theorem covering {m t k : ℕ} (hm : m ≤ t) (ht : 4 ≤ t)
    (hk : t ≤ k + 2 + max 2 (t-m)) (h4 : t = 4 → m ≤ 2) (h5 : t = 5 → m ≤ 4) :
    ((m:ℝ)-theta/R)*lp ≤
      1-(theta:ℝ) + ((R:ℝ)-1)*((t:ℝ)-2) + 0.428*(k:ℝ) := by
  have hlp : (lp:ℝ) ≤ 0.365 := by norm_num [lp,ell]
  have hr : 0.16 ≤ (R:ℝ)-1 := by
    norm_num [R,B,f,zeta,v,rho,mu]
  have hθ : 0.749 ≤ 1-(theta:ℝ)+(theta:ℝ)/R*lp := by
    norm_num [R,B,f,zeta,v,rho,mu,lp,ell,theta]
  have ha : 365*m+320 ≤ 749+160*t+428*k := by omega
  have he : 365*(m:ℝ)+320 ≤ 749+160*(t:ℝ)+428*(k:ℝ) := by exact_mod_cast ha
  have hb : 2 ≤ (t:ℝ) := by exact_mod_cast (by omega : 2 ≤ t)
  linarith only [he,hθ,mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hb)]

theorem high : ((3:ℝ)-theta/R)*lp ≤
    1-(theta:ℝ)+((R:ℝ)-1)*(4-2) + ((k0:ℝ)-f)/2 := by
  norm_num [R,B,f,zeta,v,rho,mu,lp,ell,theta,k0]

theorem low : (R:ℝ)*((aH:ℝ)-3*(1-(f:ℝ)-2*theta))/(2*theta) ≤
    1-(theta:ℝ)+((R:ℝ)-1)*(4-2) := by
  norm_num [R,B,f,zeta,v,rho,mu,aH,theta]

end Reservations.Paths.Price.Inactive
