import Reservations.ChildPrice

/-! # The first remaining-child range, including zero excess -/
noncomputable section
namespace Reservations.Child
open Column Envelope
set_option maxHeartbeats 2800000
variable {e : ℝ}

theorem choice_small (he : 0 ≤ e) (hu : e ≤ (y0:ℝ)) :
    choice e ≤ (joint0:ℝ) * e := by
  have h0 : 0 < (y0:ℝ) := by norm_num [y0]
  have h1 : e ≤ 0.0091 := hu.trans (by norm_num [y0])
  have h2 : e/(y0:ℝ) ≤ distribution e := by
    refine le_min ((div_le_one h0).mpr hu) ?_
    rw [div_le_iff₀ h0]
    norm_num [y0]
    linarith only [he]
  have h3 : 0 ≤ (rho:ℝ)*gamma :=
    by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ rho*gamma)
  have eq : (joint0:ℝ) = max ((gamma:ℝ)*((mu:ℝ)*0.20+(rho:ℝ)/2))
      ((R:ℝ)/(2*theta)-(rho:ℝ)*gamma/(2*y0)) := by
    unfold joint0 Column.joint
    push_cast
    norm_num
  rw [choice,pole,ite_eq_left h1,eq,max_mul_of_nonneg _ _ he]
  apply max_le_max
  · exact le_of_eq (by ring)
  · linear_combination (mul_le_mul_of_nonneg_left h2 h3) / 2

theorem small_raw (coeff : ℝ) (he : 0 ≤ e) (hu : e ≤ (y0:ℝ)) :
    raw coeff e ≤ ((k:ℝ)-ded+(cStar:ℝ)*chi/2+2*(gamma:ℝ)+joint0)*e +
      (gamma:ℝ)*rho*(e/max (g:ℝ) e) := by
  have hy : e ≤ (y:ℝ) := hu.trans (by norm_num [y0,y])
  have ht : e ≤ (aH:ℝ) := hu.trans (by norm_num [y0,aH])
  have hct : e ≤ (cT:ℝ) := hu.trans (by norm_num [y0,cT])
  have hf : e ≤ (fixed:ℝ) := hu.trans (by norm_num [y0,fixed])
  have h₁ : e ≤ 0.020 := hu.trans (by norm_num [y0])
  have h₂ : e ≤ 0.045 := by linarith
  have h₃ : e ≤ 0.2 := by linarith
  have h₄ : ¬ 0.24 < e := by linarith
  unfold raw Child.path head spoke
  simp only [base,terminal,terminalRate,joint,tollTerm,localTerm,exterior,phiSmall,
    hy,ht,hu,h₁,h₄,ite_true,ite_false,min_eq_left hu,max_eq_left (sub_nonpos.mpr hct),
    max_eq_left (sub_nonpos.mpr hf),max_eq_left (sub_nonpos.mpr h₂),max_eq_left (sub_nonpos.mpr h₃)]
  linear_combination choice_small he hu

theorem cap_neg (e : ℝ) :
    max (-(A:ℝ)*e) (-(A:ℝ)*hp) = -(A:ℝ)*min e (hp:ℝ) := by
  have ha : 0 ≤ (A:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ A)
  have h := neg_nonpos.mpr ha
  rcases le_total e (hp:ℝ) with le|le
  · rw [min_eq_left le,max_eq_left (mul_le_mul_of_nonpos_left le h)]
  · rw [min_eq_right le,max_eq_right (mul_le_mul_of_nonpos_left le h)]

theorem low_value (e : ℝ) (b : Bool) :
    value (low b) e =
      ((k:ℝ)-ded+(cStar:ℝ)*chi/2+2*(gamma:ℝ)+joint0-omega)*e +
      (if b then (gamma:ℝ)*rho/g*e else (gamma:ℝ)*rho) - (A:ℝ)*min e (hp:ℝ) := by
  cases b <;>
    simp only [low,value,ite_true,ite_false,Bool.false_eq_true] <;>
    push_cast <;> simp only [zero_mul,add_zero,zero_add,cap_neg] <;> ring

theorem small (coeff : ℝ) (he : 0 ≤ e) (hu : e ≤ (y0:ℝ)) :
    Majorized e (net coeff e) := by
  have h := small_raw coeff he hu
  unfold net
  rcases le_total e (g:ℝ) with h₁|h₁
  · have mem : (⟨0,g,low true,6.365264911⟩ : Panel) ∈ panels :=
      List.mem_cons_self
    refine .inl ⟨_,mem,by simpa using he,h₁,?_⟩
    change _ ≤ value (low true) e
    rw [low_value,ite_eq_left rfl]
    rw [max_eq_left h₁] at h
    linear_combination h
  · have mem : (⟨g,y0,low false,6.365264911⟩ : Panel) ∈ panels :=
      List.mem_cons_of_mem _ List.mem_cons_self
    refine .inl ⟨_,mem,h₁,hu,?_⟩
    change _ ≤ value (low false) e
    rw [low_value,ite_eq_right (by decide : ¬false = true)]
    rw [max_eq_right h₁,div_self (powers.1.trans_le h₁).ne'] at h
    linear_combination h

end Reservations.Child
