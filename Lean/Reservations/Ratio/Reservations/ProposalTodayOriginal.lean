import Reservations.ProposalTodayIncoming

/-!
# The unrefined assigned intervals of §8

The implementation uses the common 151-row partition. The printed
assigned column combines the early rows into the three intervals
ending at 0.010, 0.015 and 0.020. Verify the multiplier for each of
the three original lower endpoints too, so this statement applies
directly to the assigned column in the manuscript.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
open Column
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

def firstChecks (a b : ℚ) := test a a K 0.97 0.98 0 2.70 1.60 &&
  test a b K 0.97 0.98 0 2.70 1.60

theorem first_checked :
    firstChecks 0 0.010 = true ∧ firstChecks 0.010 0.015 = true ∧
      firstChecks 0.015 0.020 = true := by decide +kernel

def printed (z : Sites.HeadRow) : ℚ :=
  if z.hi ≤ 0.010 then 0 else
  if z.hi ≤ 0.015 then 0.010 else
  if z.hi ≤ 0.020 then 0.015 else z.lo

def valid (z : Sites.HeadRow) := decide
  (0 ≤ printed z ∧ printed z ≤ z.lo ∧
    ((printed z = 0 ∧ z.hi ≤ 0.010) ∨
    (printed z = 0.010 ∧ z.hi ≤ 0.015) ∨
    (printed z = 0.015 ∧ z.hi ≤ 0.020) ∨
    (printed z = z.lo ∧ 0.020 ≤ z.lo)))

theorem valid_print : Sites.headRows.all valid = true := by decide +kernel

variable {a b : ℚ} {e u T : ℝ}

theorem first_model (hc : firstChecks a b = true) (ha : 0 ≤ a)
    (hb : b ≤ 0.020) (hd : b ≤ a+0.01) (hl : (a:ℝ) ≤ e) (he : e ≤ (b:ℝ)) :
    Model a e K 0.97 0.98 0 2.70 1.60 := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hc
  have G := (checked l).interval (checked r) hl he
  push_cast at G
  have hn := Rat.cast_nonneg (K:=ℝ) |>.mpr ha
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hb
  have h₃ := (Rat.cast_le (K:=ℝ)).mpr hd
  push_cast at h₂ h₃
  refine ⟨G,hn,by linarith,hl,by linarith,Kpos,.inl rfl,.inl rfl,.inl ⟨rfl,?_⟩,?_,?_⟩
  · unfold peak cut;linarith
  · unfold cut;linarith
  simp only [mid,zero_mul,add_zero]
  unfold cut;linarith

theorem printed_price {z : Sites.HeadRow} (hz : z ∈ Sites.headRows)
    (he : (z.lo:ℝ) ≤ e) (hb : e ≤ (z.hi:ℝ))
    (hu : e < u) (hi : u ≤ 1/2) (ht : 0 ≤ T) (hl : T < u-e) :
    (z.assigned:ℝ) ≤ (K:ℝ)*score e u T*mult (printed z) u := by
  have h := of_decide_eq_true (List.all_eq_true.mp valid_print z hz)
  have up := of_decide_eq_true (List.all_eq_true.mp Sites.Low.cuts z hz)
  have bound : (z.assigned:ℝ) ≤ 1 := (Rat.cast_le.mpr up.2.2.2.1).trans_eq Rat.cast_one
  have low := ((Rat.cast_le (K:=ℝ)).mpr h.2.1).trans he
  have first {v : ℚ} (hv : z.hi ≤ v) (hv' : v ≤ 0.020)
      (hv'' : v ≤ printed z+0.01) (HC : firstChecks (printed z) v = true) :
      (z.assigned:ℝ) ≤ (K:ℝ)*score e u T*mult (printed z) u :=
    bound.trans (model_price (first_model HC h.1 hv' hv'' low
      (hb.trans (Rat.cast_le.mpr hv))) hu hi ht hl)
  obtain ⟨h₁,h₂,h₃⟩ := first_checked
  rcases h.2.2 with ⟨l,hv⟩|⟨l,hv⟩|⟨l,hv⟩|⟨l,_⟩
  · exact first hv (by norm_num) (by rw [l];norm_num) (by rw [l];exact h₁)
  · exact first hv (by norm_num) (by rw [l];norm_num) (by rw [l];exact h₂)
  · exact first hv le_rfl (by rw [l];norm_num) (by rw [l];exact h₃)
  rw [l]
  exact assigned_row hz he hb hu hi ht hl

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.printed_price
