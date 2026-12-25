import Reservations.SiteHighFunded

/-! # Retaining secondary fees for two small ends at a high site -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

theorem twoSmall_site_fee (L : D.Schedules hx) (i : Fin L.m)
    (hn : (L.step i).increase (L.site i) ≠ 0) (full : (L.localPlan (L.site i)).Full) (hz0 : (fH:ℝ) ≤ (L.trial i).z)
    (hl : (L.trial i).left ≤ (y:ℝ)) (hr : (L.trial i).right ≤ (y:ℝ)) :
    siteCharge L L.sideCredit i + memberBill L i + componentFees L i ≤ 0 := by
  obtain ⟨hl0,hr0⟩ := sc_cut L i
  obtain ⟨hx0,hb0,hbθ,hfz⟩ := L.valid i
  have hk : (k0:ℝ) ≤ (fH:ℝ) := by exact_mod_cast (by decide +kernel : k0 ≤ fH)
  have hE := sc_left_right L i
  have hinc := siteIncrement_le L i full
  have hY : componentFees L i + (Column.B:ℝ)/Column.v ≤ siteY L L.sideCredit i :=
    (L.localPlan _).secondary_covers_J hx (L.in_plan i) hn
  have yn : 0 ≤ (scYd:ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ scYd)
  have bn : 0 ≤ (Column.B:ℝ)/Column.v := div_nonneg Paths.Global.b_pos.le Paths.Global.v_pos.le
  set α := Incidence.alpha Incidence.paperPolicy.θ (L.trial i).z with hαdef
  have hz1 : (L.trial i).z ≤ 1 := by
    change 1 - (L.trial i).x - (L.trial i).b ≤ 1
    linarith
  have hf0 : (0:ℝ) ≤ (f:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ f)
  have hz0' : 0 ≤ (L.trial i).z := hf0.trans hfz
  have hodds : Incidence.odds Incidence.paperPolicy.θ = (scQ:ℝ) := by
    change (theta:ℝ)/(1-(theta:ℝ)) = _
    simp only [scQ]
    push_cast
    ring
  have hα1 : α ≤ 1 := by
    rw [hαdef]
    unfold Incidence.alpha
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hα0 : 0 ≤ α := by
    rw [hαdef]
    unfold Incidence.alpha
    split_ifs with h1
    · exact zero_le_one
    · have hlt : (L.trial i).z < 1 := lt_of_le_of_ne hz1 h1
      exact le_min zero_le_one (div_nonneg (mul_nonneg (Incidence.odds_nonneg
        Incidence.paperPolicy.theta_nn Incidence.paperPolicy.theta_lt) hz0') (by linarith))
  have hαq : (L.trial i).z ≤ 1/2 → α ≤ (scQ:ℝ)*(L.trial i).z/(1-(L.trial i).z) := by
    intro hh
    rw [hαdef]
    unfold Incidence.alpha
    rw [ite_eq_right (by intro he; linarith), hodds]
    exact min_le_right _ _
  have hc := twoSmall_checkY' (E := L.excess i) hz0 (by linarith) (by linarith) hα1 hαq
  have hm := (memberBill_le_memberCharge L i).trans (sc_memberCharge_le L i hl0 hr0)
  have hcq : (0:ℝ) ≤ (cQ:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ)
  have hb2 : (cQ:ℝ)*(α*(2 + 2*(L.trial i).z + 2*(L.trial i).b + L.excess i)) ≤
      (cQ:ℝ)*α*(2+2*(L.trial i).z+2*(theta:ℝ)+L.excess i) := by
    have := mul_le_mul_of_nonneg_left (show 2*(L.trial i).b ≤ 2*(theta:ℝ) by linarith)
      (mul_nonneg hcq hα0)
    nlinarith
  have hinc' := mul_le_mul_of_nonneg_left hinc hcq
  rw [siteCharge, allowance_eq_scAllow, sc_lowAllowance L i (hk.trans hz0)]
  linarith


end Reservations.Assembly
