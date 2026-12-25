import Reservations.ChildPrice

/-!
# The remaining-child price from the small cutoff through y
The pole rule and the small exterior rebate use different endpoints.
The mixed surcharge may start earlier in the upper bound.
-/
noncomputable section
namespace Reservations.Child
open Column Envelope
set_option maxHeartbeats 3400000
set_option maxRecDepth 16384
variable {e : ℝ}

def poleAt (small : Bool) (e : ℝ) := if small then 0.20*e else e-0.0091/2
def selectAt (small : Bool) (e : ℝ) :=
  max ((gamma:ℝ)*(mu*poleAt small e+(rho:ℝ)*e/2))
    ((R:ℝ)/(2*theta)*e-(rho:ℝ)*gamma/2)
def middleExt (small mix : Bool) (e : ℝ) :=
  (cStar:ℝ)*chi*((phi:ℝ)*e - (if small then ((phi:ℝ)-0.5)*y0 else 0) +
    (if mix then 0.0339*(2+e) else 0))

theorem select_value (b : Bool) (e : ℝ) :
    value (.top (if b then .line (gamma*(mu*0.20+rho/2)) 0
      else .line (gamma*(mu+rho/2)) (-gamma*mu*0.0091/2))
      (.line (R/(2*theta)) (-rho*gamma/2))) e = selectAt b e := by
  cases b <;> simp only [selectAt,poleAt,Bool.false_eq_true,ite_false,ite_true,value] <;>
    push_cast <;> congr 1 <;> ring

theorem middle_value (ca cb : ℚ) (small lowPole mix : Bool) (e : ℝ) :
    value (middle ca cb small lowPole mix) e =
    value common e + selectAt lowPole e + middleExt small mix e +
    (gamma:ℝ)*(rho+((ca:ℝ)*e+cb)+e/2-(2-e)/1272) - (A:ℝ)*hp +
    (cStar:ℝ)*toll*max 0 (e-fixed) + 1.25*max 0 (e-0.2) + 0.118*max 0 (e-0.045) := by
  have h0 : 0 ≤ cStar*toll := by decide +kernel
  have e1 := hinge_value h0 fixed e
  have e2 := hinge_value (a:=1.25) (by decide +kernel) 0.2 e
  have e3 := hinge_value (a:=0.118) (by decide +kernel) 0.045 e
  unfold middle
  rw [value,value,value,select_value]
  simp only [value,e1,e2,e3,middleExt]
  cases small <;> cases mix <;>
    simp only [ite_true,Bool.false_eq_true,ite_false] <;> push_cast <;> ring

theorem middle_choice (small : Bool) (lo : (y0:ℝ) ≤ e)
    (low : small = true → e ≤ 0.0091) : choice e ≤ selectAt small e := by
  have he : 1 ≤ 154*e := by norm_num [y0] at lo; linarith
  have hp : pole e ≤ poleAt small e := by
    cases small
    · simp only [pole,poleAt,Bool.false_eq_true,ite_false]
      norm_num [y0] at lo
      split <;> linarith
    · simp [pole,poleAt,low rfl]
  have h₁ : 0 ≤ (mu:ℝ) := by norm_num [mu,rho]
  have h₂ : 0 ≤ (gamma:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ gamma)
  rw [choice,selectAt,distribution,min_eq_left he,mul_one]
  exact max_le_max (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hp h₁) le_rfl) h₂) le_rfl

theorem middle_ext (small mix : Bool) (lo : (y0:ℝ) ≤ e) (hi : e ≤ (y:ℝ))
    (bound : small = true → e ≤ 0.020) (mixed : 0.24 < e → mix = true) :
    exterior e ≤ middleExt small mix e := by
  have hc : 0 ≤ (cStar:ℝ)*chi :=
    by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cStar*chi)
  have h₁ : 0 ≤ ((phi:ℝ)-0.5)*y0 := by norm_num [phi,y0]
  have he : 0 ≤ 0.0339*(2+e) := by norm_num [y0] at lo; linarith
  rw [exterior,ite_eq_left hi,middleExt,phiSmall,min_eq_right lo]
  refine mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub le_rfl ?_) ?_) hc
  · by_cases h : small = true
    · rw [ite_eq_left h,ite_eq_left (bound h)]
    rw [ite_eq_right h]
    split <;> first | exact h₁ | exact le_rfl
  · by_cases h : 0.24 < e
    · rw [ite_eq_left h,ite_eq_left (mixed h)]
    rw [ite_eq_right h]
    split <;> first | exact he | exact le_rfl

theorem middle_price (coeff : ℝ) (ca cb : ℚ) (small lowPole mix : Bool)
    (lo : (y0:ℝ) < e) (hi : e ≤ (y:ℝ))
    (bound : small = true → e ≤ 0.020) (mixed : 0.24 < e → mix = true)
    (low : lowPole = true → e ≤ 0.0091)
    (hl : loss coeff e = (ca:ℝ)*e + cb + e/2 - (2-e)/1272) :
    net coeff e ≤ value (middle ca cb small lowPole mix) e := by
  have h₁ := middle_choice lowPole lo.le low
  have h₂ := middle_ext small mix lo.le hi bound mixed
  have ht : e ≤ (aH:ℝ) := hi.trans (by norm_num [y,aH])
  have hp : (Column.hp:ℝ) ≤ e := (by norm_num [Column.hp,y0] :
    (Column.hp:ℝ) ≤ (y0:ℝ)).trans lo.le
  have he : distribution e = 1 := by
    unfold distribution
    apply min_eq_left
    norm_num [y0] at lo
    linarith
  rw [middle_value,common_value,net,raw,Child.path,head,spoke,joint,tollTerm,localTerm,
    ite_eq_right lo.not_ge,min_eq_right hp,hl]
  simp only [terminalRate,terminal,ite_eq_left hi,ite_eq_left ht,he,sub_self,mul_zero,
    zero_div,zero_mul]
  linear_combination h₁ + h₂

end Reservations.Child
