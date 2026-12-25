import Reservations.HeadT1Integral
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Pricing the small-excess interval of §8

Both end prices of the affine mixture in Eq. head:T1 are checked using
the constants printed in the manuscript. Their weighted sum handles a
zero arrival price without dividing by that price.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Column Child
set_option maxHeartbeats 3200000

theorem endpoints {e : ℝ} (he : 0 ≤ e) (hg : e ≤ (g:ℝ)) :
    ((rho:ℝ) + 1.5*e)*distribution e + area e / (2-(g:ℝ)) ≤ e*(2+(rho:ℝ)/g) ∧
    ((rho:ℝ) + 2 + e)*distribution e + area e / (2-(g:ℝ)) ≤
      e*(2+(rho:ℝ)/g+2*alpha) := by
  unfold area distribution
  by_cases h : e ≤ 1/154
  · rw [ite_eq_left h,min_eq_right (by linarith only [h] : 154*e ≤ 1)]
    have hq : e^2 ≤ e/154 := by nlinarith only [mul_le_mul_of_nonneg_left h he]
    norm_num [rho,g,alpha]
    constructor <;> linarith only [hq,he]
  · rw [ite_eq_right h,min_eq_left (by linarith only [h] : 1 ≤ 154*e)]
    norm_num [rho,g,alpha] at hg ⊢
    constructor <;> linarith only [hg,h]

theorem T1 {e d₀ : ℝ} (he : 0 ≤ e) (hg : e ≤ (g:ℝ))
    (hd : 0 ≤ d₀) (hh : d₀ ≤ 1) :
    ((rho:ℝ) + 2*d₀ + (3/2-d₀/2)*e)*distribution e + area e / (2-(g:ℝ)) ≤
      e*(2+(rho:ℝ)/g+2*alpha*d₀) := by
  obtain ⟨h₀,h₁⟩ := endpoints he hg
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_left h₁ hd]

theorem local_endpoints {e : ℝ} (he : 0 ≤ e) (hy : e ≤ (y0:ℝ)) (coeff : ℝ) :
    (1.5*e)*distribution e + restore e ≤ localTerm coeff e ∧
    (2+e)*distribution e + restore e ≤ localTerm coeff e + 2*(alpha:ℝ)*e := by
  rw [localTerm,ite_eq_left hy]
  rcases le_total e (g:ℝ) with small|large
  · rw [max_eq_left small]
    obtain ⟨h₀,h₁⟩ := endpoints he small
    have h : restore e ≤ area e / (2-(g:ℝ)) := by
      rw [restore,ite_eq_left he]
      exact min_le_right _ _
    constructor <;> linarith only [h₀,h₁,h]
  rw [max_eq_right large,distribution,min_eq_left (by linarith only [large,cutoff] : 1 ≤ 154*e)]
  have ep : 0 < e := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/154) (cutoff.trans large)
  have hsum : e*(2+(rho:ℝ)/e) = 2*e+(rho:ℝ) := by field_simp
  rw [hsum]
  have hα : 1 ≤ (alpha:ℝ)*e := by
    norm_num [g,alpha] at large ⊢
    linarith only [large]
  constructor <;> linarith only [restore_half he,hα,he]

theorem small_cell {e s D a : ℝ} (he : 0 ≤ e) (hy : e ≤ (y0:ℝ)) (coeff : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ D) (hprice : a = (mu:ℝ)*s+D) :
    ((mu:ℝ)*s*1.5*e + D*(2+e))*distribution e + a*restore e ≤
      a*localTerm coeff e + 2*(alpha:ℝ)*D*e := by
  rw [hprice]
  have hp : 0 ≤ (mu:ℝ)*s := mul_nonneg (by norm_num [mu,rho]) hs
  obtain ⟨h₀,h₁⟩ := local_endpoints he hy coeff
  linarith only [mul_le_mul_of_nonneg_left h₀ hp,mul_le_mul_of_nonneg_left h₁ hd]

theorem gap_small : 2*(alpha:ℝ)*gamma*rho-1.23*chi*rho ≤ (Ggap:ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr
    (show 2*alpha*gamma*rho-1.23*chi*rho ≤ Ggap by decide +kernel)
  push_cast at h
  exact h

theorem gap_large : (gamma:ℝ)*rho*(2/y0+1) ≤ (Ggap:ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr
    (show gamma*rho*(2/y0+1) ≤ Ggap by decide +kernel)
  push_cast at h
  exact h

theorem skipped_large {e k : ℝ} (hy : (y0:ℝ) ≤ e) (hk : 0 ≤ k) :
    (gamma:ℝ)*rho*k*(2+e) ≤ (Ggap:ℝ)*k*e := by
  have hp : (0:ℝ) < y0 := by norm_num [y0]
  have hy' : 2 + e ≤ (2/(y0:ℝ)+1)*e := by
    rw [add_mul,one_mul]
    exact add_le_add (by rw [div_mul_eq_mul_div,le_div_iff₀ hp]; linarith only [hy]) le_rfl
  have h := mul_le_mul_of_nonneg_left hy' (mul_nonneg
    (show 0 ≤ (gamma:ℝ)*rho by exact_mod_cast (show (0:ℚ) ≤ gamma*rho by decide +kernel)) hk)
  linarith only [h,mul_le_mul_of_nonneg_right gap_large (mul_nonneg hk (hp.le.trans hy))]

theorem mixed_reduction {C k e s a : ℝ} (hC : 1.23 ≤ C) (hk : 0 ≤ k) (he : 0 ≤ e)
    (hs : s = (chi:ℝ)*a - (1-(chi:ℝ))*k) :
    s*C*e + 2*(alpha:ℝ)*gamma*rho*k*e ≤ (chi:ℝ)*a*C*e + (Ggap:ℝ)*k*e := by
  have pay := mul_le_mul_of_nonneg_right gap_small (mul_nonneg hk he)
  have eq : 1-(chi:ℝ) = (chi:ℝ)*rho := by norm_num [chi,mu,rho]
  have nn : 0 ≤ (chi:ℝ)*rho := by norm_num [chi,mu,rho]
  rw [hs,eq]
  linarith only [pay,mul_le_mul_of_nonneg_right hC (mul_nonneg nn (mul_nonneg hk he))]

end Reservations.Laminar.HeadT1
