import Reservations.ChildLarge

/-! # The terminal and exterior charges from 0.4 through two -/
noncomputable section
namespace Reservations.Child
open Column Envelope
set_option maxHeartbeats 3400000
set_option maxRecDepth 16384
variable {e : ℝ}

theorem high_raw (coeff : ℝ) (he : 0.4 ≤ e) (upper : e ≤ 2) :
    net coeff e =
      value common e + (cQ:ℝ)*chi*phiHigh e + terminal (terminalRate e) e +
      ((R:ℝ)-(A:ℝ)*hp+(gamma:ℝ)*(2+1.5*e-(2-e)/1272)) - (gamma:ℝ)*localRebate e := by
  have hy : (y:ℝ) < e := lt_of_lt_of_le (by norm_num [y]) he
  have l : ¬e < 0.093 := by linarith
  have h : e ≤ 4 := by linarith
  rw [net_big coeff hy]
  simp only [joint,loss,exterior,ite_eq_right hy.not_ge,ite_eq_left h,ite_eq_right he.not_gt,
    ite_eq_right l,max_eq_right (sub_nonneg.mpr upper)]
  ring

theorem rebate_first (h : e ≤ 1) :
    -(gamma:ℝ)*localRebate e =
      max (-(gamma:ℝ)*0.7115) ((gamma:ℝ)*0.140*e + -(gamma:ℝ)*0.793) := by
  have hn : -(gamma:ℝ) ≤ 0 :=
    neg_nonpos.mpr (by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ gamma))
  rw [localRebate,ite_eq_left h]
  have eq : (gamma:ℝ)*0.140*e + -(gamma:ℝ)*0.793 =
      -(gamma:ℝ)*(0.793-0.140*e) := by ring
  rw [eq]
  rcases le_total (0.7115:ℝ) (0.793-0.140*e) with le|le
  · rw [min_eq_left le,max_eq_left (mul_le_mul_of_nonpos_left le hn)]
  · rw [min_eq_right le,max_eq_right (mul_le_mul_of_nonpos_left le hn)]

theorem early (coeff : ℝ) (l q : ℚ) (hl : l < 1) (hn : 0 ≤ l)
    (lo : 0.4 ≤ e) (up : e ≤ 1) (eq : terminalRate e = (q:ℝ)) :
    net coeff e ≤ value (high l q) e := by
  have hr : 0 ≤ (rH:ℝ) := by norm_num [rH]
  have h := bound_curve l rH (cQ*chi) 0 (by decide +kernel)
    (by simpa only [Rat.cast_zero] using tangent hr (by exact_mod_cast hn : 0 ≤ (l:ℝ)) (show 0 ≤ e by linarith))
  rw [high_raw coeff lo (by linarith),phiHigh,ite_eq_left up,eq]
  unfold high
  simp only [ite_eq_left hl,ite_eq_right hl.ne,value,terminal_value]
  push_cast at h ⊢
  simp only [zero_mul,zero_add,← rebate_first up]
  linear_combination h

theorem late (coeff : ℝ) (lo : 1 < e) (up : e < 2) :
    net coeff e ≤ value (high 1 fH) e := by
  have ha : (aH:ℝ) < e := lt_trans (by norm_num [aH]) lo
  have hp : 0 ≤ (cQ:ℝ)*chi :=
    by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*chi)
  have ht := variable_tangent lo.le
  have bound : (cQ:ℝ)*chi*phiBase (variableRate e) e ≤
      value (upperTangent (rB*CB/CH) 1 ((rB*CB/CH-rB)*(3-phi)/5) (cQ*chi)) e := by
    rw [tangent_value,phiBase,mul_max_of_nonneg _ _ hp]
    push_cast
    refine max_le_max (le_of_eq (by ring)) ?_
    exact mul_le_mul_of_nonneg_left ht hp
  rw [high_raw coeff (by linarith) up.le,phiHigh,ite_eq_right lo.not_ge,ite_eq_left up,
    terminalRate,ite_eq_right ha.not_ge,ite_eq_right lo.not_ge,localRebate,ite_eq_right lo.not_ge,
    max_eq_right (sub_nonneg.mpr up.le)]
  unfold high
  simp only [lt_self_iff_false,ite_false,ite_true,value,terminal_value]
  push_cast
  linear_combination bound

theorem tail_charge (coeff : ℝ) (h : 2 ≤ e) : Majorized e (net coeff e) := by
  have hy : (y:ℝ) < e := lt_of_lt_of_le (by norm_num [y]) h
  have ha : (aH:ℝ) < e := lt_of_lt_of_le (by norm_num [aH]) h
  have hr : ¬ e < 0.4 := by linarith
  have hl : ¬ e < 0.093 := by linarith
  have hlo : ¬ e ≤ 1 := by linarith
  rw [net_big coeff hy]
  simp only [joint,loss,exterior,phiHigh,terminalRate,localRebate,
    ite_eq_right hy.not_ge,ite_eq_right ha.not_ge,ite_eq_right hr,ite_eq_right hl,
    ite_eq_right hlo,ite_eq_right h.not_gt,max_eq_left (sub_nonpos.mpr h)]
  by_cases h4 : e ≤ 4
  · refine at_panel (l:=2) (r:=4) (f:=far false) (i:=86) (cap:=6.556297646)
      (by decide +kernel) rfl (by simpa using h) (by simpa using h4) ?_
    unfold far
    simp only [value,terminal_value,ite_eq_left h4,Bool.false_eq_true,ite_false]
    push_cast
    exact le_of_eq (by ring)
  · refine .inr ⟨(lt_of_not_ge h4).le,?_⟩
    unfold far
    simp only [value,terminal_value,ite_eq_right h4,ite_true]
    push_cast
    exact le_of_eq (by ring)

theorem high_charge (coeff : ℝ) (lo : 0.4 ≤ e) : Majorized e (net coeff e) := by
  by_cases h : e ≤ (aH:ℝ)
  · have hu := h.trans (by norm_num [aH] : (aH:ℝ) ≤ 1)
    have heq : terminalRate e = (f:ℝ) := ite_eq_left h
    exact at_panel (i:=83) (l:=0.4) (cap:=6.556297646) (by decide +kernel) rfl
      ((by norm_num : ((0.4:ℚ):ℝ) ≤ 0.4).trans lo) h (early coeff 0.4 f (by decide +kernel) (by decide +kernel) lo hu heq)
  by_cases hu : e ≤ 1
  · have heq : terminalRate e = (k0:ℝ) := by simp [terminalRate,h,hu]
    exact at_panel (i:=84) (r:=1) (cap:=6.556297646) (by decide +kernel) rfl
      (le_of_not_ge h) (by simpa using hu) (early coeff aH k0 (by decide +kernel) (by decide +kernel) lo hu heq)
  rcases lt_or_ge e 2 with a|a
  · exact at_panel (i:=85) (l:=1) (r:=2) (cap:=6.556297646) (by decide +kernel) rfl
      (by simpa using (le_of_not_ge hu)) (by simpa using a.le) (late coeff (lt_of_not_ge hu) a)
  · exact tail_charge coeff a

end Reservations.Child
