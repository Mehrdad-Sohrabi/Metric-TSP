import Reservations.ChildPrice

/-! # Tangent reduction for the interval from y through 0.4 -/
noncomputable section
namespace Reservations.Child
open Column Envelope
set_option maxHeartbeats 3000000
variable {e : ℝ}

theorem net_big (coeff : ℝ) (h : (y:ℝ) < e) :
    net coeff e = value common e + terminal (terminalRate e) e + joint e +
      (gamma:ℝ)*loss coeff e + exterior e - (A:ℝ)*hp := by
  have hy : (y0:ℝ) < e := lt_trans (by norm_num [y0,y]) h
  have ht : (hp:ℝ) < e := powers.2.2.2.2.2.2.2.2.2.2.trans hy
  rw [common_value,net,raw,Child.path,spoke,head,localTerm,tollTerm,
    ite_eq_right h.not_ge,ite_eq_right h.not_ge,ite_eq_right h.not_ge,ite_eq_right hy.not_ge,min_eq_right ht.le]
  ring

theorem bound_curve (m r c₀ a : ℚ) (hh : 0 ≤ c₀)
    (h : curve r e ≤ lineAt r m a e) :
    (c₀:ℝ)*phiBase r e ≤ value (upperTangent r m a c₀) e := by
  have hn : 0 ≤ (c₀:ℝ) := by exact_mod_cast hh
  rw [tangent_value,phiBase,mul_max_of_nonneg _ _ hn,mul_assoc]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left h hn)

theorem large_price (m : ℚ) (hm : 0 ≤ m) (coeff : ℝ)
    (hy : (y:ℝ) < e) (he : e < 0.4) : net coeff e ≤ value (large m) e := by
  have h₁ : 0.093 ≤ e := le_trans (by norm_num [y]) hy.le
  have h₂ : e ≤ (aH:ℝ) := he.le.trans (by norm_num [aH])
  have h₃ : e ≤ 4 := by linarith
  have h₄ : 0 ≤ 2-e := by linarith
  have h₅ : 0 ≤ e := by linarith
  have hr : 0 ≤ (r0:ℝ) := by norm_num [r0]
  have h := bound_curve m r0 (cStar*chi) 0 (by decide +kernel)
    (by simpa only [Rat.cast_zero] using tangent hr (by exact_mod_cast hm : 0 ≤ (m:ℝ)) h₅)
  rw [net_big coeff hy,large,value,value,value]
  simp only [terminalRate,ite_eq_left h₂,terminal,sub_self,mul_zero,zero_div,zero_mul,
    joint,ite_eq_right hy.not_ge,ite_eq_left h₃,loss,ite_eq_right h₁.not_gt,
    ite_eq_left he,max_eq_right h₄,exterior]
  push_cast at h ⊢
  linear_combination h

set_option maxRecDepth 16384

theorem at_panel {l r cap : ℚ} {f : Form} {a : ℝ} {i : ℕ} (hi : i < 87)
    (eq : panels.get ⟨i,all_panels.1.symm ▸ hi⟩ = ⟨l,r,f,cap⟩)
    (hl : (l:ℝ) ≤ e) (hr : e ≤ (r:ℝ)) (h : a ≤ value f e) : Majorized e a := by
  refine .inl ⟨⟨l,r,f,cap⟩,?_,hl,hr,h⟩
  rw [← eq]
  exact List.get_mem _ _

theorem large_charge (coeff : ℝ) (hy : (y:ℝ) < e) (he : e < 0.4) :
    Majorized e (net coeff e) := by
  rcases le_total e (cT:ℝ) with h|h
  · exact at_panel (i:=81) (cap:=6.556297646) (by decide) rfl hy.le h
      (large_price y (by decide +kernel) coeff hy he)
  · have up : e ≤ ((0.4:ℚ):ℝ) := by exact he.le.trans (by norm_num)
    exact at_panel (i:=82) (cap:=6.556297646) (by decide) rfl h up
      (large_price 0.4 (by decide +kernel) coeff hy he)

end Reservations.Child
