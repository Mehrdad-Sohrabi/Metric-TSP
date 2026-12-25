import Reservations.ProposalTodayCapI
import Reservations.ProposalTodayCapY
import Reservations.ProposalTodayPrices

/-!
# Four table intervals for widths through 0.28

The threshold K divided by the bonus suffices at the four upper
endpoints. For larger widths we quantify the available ordinary
activation evaluated against the target 0.5.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Column
set_option maxHeartbeats 5000000
set_option maxRecDepth 17000
variable {e u T : ℝ} {j : ℚ}

def capped (j : ℚ) : ℚ :=
  if j < 0.06 then 1 else if j < 0.08 then 0.95 else if j < 0.10 then 0.87 else
    if j < 0.14 then 0.69 else 0

def capTable (r b : ℚ) := capTests 0 (K/b) && capTests r (K/b)
theorem cap_checked :
    capTable 0.06 1 = true ∧ capTable 0.08 0.95 = true ∧
    capTable 0.10 0.87 = true ∧ capTable 0.14 0.69 = true := by decide +kernel

theorem cap_pays {r b : ℚ} (c : capTable r b = true) (hb : 0 < b)
    (hn : 0 ≤ e) (he : e ≤ 0.14) (hr : e ≤ (r:ℝ)) (hu : e < u)
    (hi : u ≤ 0.28) (ht : 0 ≤ T) (hl : T < u-e) :
    (b:ℝ) ≤ (K:ℝ)*min (factorI e u T) (factorY e u T) := by
  obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp c
  have z := capTests_bounds l
  rw [Rat.cast_zero] at z
  have A := z.interval (capTests_bounds h) hn hr
  have hc : 0 < (K:ℝ) := by norm_num [K]
  have h' : 0 < (b:ℝ) := Rat.cast_pos.mpr hb
  have H := le_min (A.sideI hn he hu hi ht hl) (A.sideY hn he hu hi ht hl)
  rw [Rat.cast_div, ← mul_min_of_nonneg _ _ (div_pos hc h').le, div_mul_eq_mul_div,
    le_div_iff₀ h', one_mul] at H
  exact H

theorem cap_bonus (hj : 0 ≤ j) (he : j < 0.14) (hu : (j:ℝ) < u)
    (hi : u ≤ 0.28) (ht : 0 ≤ T) (hl : T < u-j) :
    (capped j:ℝ) ≤ (K:ℝ)*min (factorI j u T) (factorY j u T) := by
  have hn : 0 ≤ (j:ℝ) := Rat.cast_nonneg.mpr hj
  have hh : (j:ℝ) ≤ 0.14 := ((Rat.cast_le (K:=ℝ)).mpr he.le).trans_eq (by norm_num)
  obtain ⟨f,g,l,m⟩ := cap_checked
  unfold capped
  split_ifs with h₁ h₂ h₃
  · exact cap_pays f (by norm_num) hn hh (Rat.cast_le.mpr h₁.le) hu hi ht hl
  · exact cap_pays g (by norm_num) hn hh (Rat.cast_le.mpr h₂.le) hu hi ht hl
  · exact cap_pays l (by norm_num) hn hh (Rat.cast_le.mpr h₃.le) hu hi ht hl
  exact cap_pays m (by norm_num) hn hh (Rat.cast_le.mpr he.le) hu hi ht hl

def ordinaryCheck (z : Sites.HeadRow) := decide (Sites.fullCoeff z ≤ 1 ∧
  0.5-3*z.lo ≤ Sites.fullCoeff z * (0.56-2*z.lo))

theorem ordinary_checked : Sites.headRows.all ordinaryCheck = true := by decide +kernel

theorem ordinary_large (hj : 0 ≤ j) (he : j < 0.24) :
    0.5-3*j ≤ Sites.Low.coeff j * (0.56-2*j) := by
  obtain ⟨z,hz,_,hl,_,hit⟩ := Sites.Low.lookupHit Sites.headRows 0 j Sites.Low.complete hj he
  have hv := of_decide_eq_true (List.all_eq_true.mp ordinary_checked z hz)
  rw [Sites.Low.coeff,hit]
  change 0.5-3*j ≤ Sites.fullCoeff z * (0.56-2*j)
  linarith only [hv.2,hl,mul_le_mul_of_nonneg_right hv.1 (sub_nonneg.mpr hl)]

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.cap_bonus
#print axioms Reservations.Exterior.Proposals.Small.Survivor.ordinary_large
