import Reservations.UltraPivot

/-! ## Kernel proof for each of the eight pivots -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset CopoSquare
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option exponentiation.threshold 300

private theorem caps6 (p a : ℕ) : Caps 6 p a (cap6 p a) := by
  intro h i hi
  by_cases low : i ≤ 6
  · rw [packedLoss_low low,zero_mul];exact Nat.zero_le _
  have hmin : 7 ≤ i := by omega
  unfold cap6 at h
  interval_cases i
  · exact Nat.ble_eq.mp h

theorem pivot6_sound : Proves 6 2 pivot6 :=
  prove_step (t:=6) (n:=1) (cap:=cap6) (more:=pivot7) (by decide)
    (fun p a => rfl) caps6 last_sound

private theorem caps5 (p a : ℕ) : Caps 5 p a (cap5 p a) := by
  intro h i hi
  by_cases low : i ≤ 5
  · rw [packedLoss_low low,zero_mul];exact Nat.zero_le _
  have hmin : 6 ≤ i := by omega
  unfold cap5 at h
  interval_cases i
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp h).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp h).2

theorem pivot5_sound : Proves 5 3 pivot5 :=
  prove_step (t:=5) (n:=2) (cap:=cap5) (more:=pivot6) (by decide)
    (fun p a => rfl) caps5 pivot6_sound

private theorem caps4 (p a : ℕ) : Caps 4 p a (cap4 p a) := by
  intro h i hi
  by_cases low : i ≤ 4
  · rw [packedLoss_low low,zero_mul];exact Nat.zero_le _
  have hmin : 5 ≤ i := by omega
  unfold cap4 at h
  interval_cases i
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp h).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2

theorem pivot4_sound : Proves 4 4 pivot4 :=
  prove_step (t:=4) (n:=3) (cap:=cap4) (more:=pivot5) (by decide)
    (fun p a => rfl) caps4 pivot5_sound

private theorem caps3 (p a : ℕ) : Caps 3 p a (cap3 p a) := by
  intro h i hi
  by_cases low : i ≤ 3
  · rw [packedLoss_low low,zero_mul];exact Nat.zero_le _
  have hmin : 4 ≤ i := by omega
  unfold cap3 at h
  interval_cases i
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2

theorem pivot3_sound : Proves 3 5 pivot3 :=
  prove_step (t:=3) (n:=4) (cap:=cap3) (more:=pivot4) (by decide)
    (fun p a => rfl) caps3 pivot4_sound

private theorem caps2 (p a : ℕ) : Caps 2 p a (cap2 p a) := by
  intro h i hi
  by_cases low : i ≤ 2
  · rw [packedLoss_low low,zero_mul];exact Nat.zero_le _
  have hmin : 3 ≤ i := by omega
  unfold cap2 at h
  interval_cases i
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).2

theorem pivot2_sound : Proves 2 6 pivot2 :=
  prove_step (t:=2) (n:=5) (cap:=cap2) (more:=pivot3) (by decide)
    (fun p a => rfl) caps2 pivot3_sound

private theorem caps1 (p a : ℕ) : Caps 1 p a (cap1 p a) := by
  intro h i hi
  by_cases low : i ≤ 1
  · rw [packedLoss_low low,zero_mul];exact Nat.zero_le _
  have hmin : 2 ≤ i := by omega
  unfold cap1 at h
  interval_cases i
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).2
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).2

theorem pivot1_sound : Proves 1 7 pivot1 :=
  prove_step (t:=1) (n:=6) (cap:=cap1) (more:=pivot2) (by decide)
    (fun p a => rfl) caps1 pivot2_sound

private theorem caps0 (p a : ℕ) : Caps 0 p a (cap0 p a) := by
  intro h i hi
  by_cases low : i ≤ 0
  · rw [packedLoss_low low,zero_mul];exact Nat.zero_le _
  have hmin : 1 ≤ i := by omega
  unfold cap0 at h
  interval_cases i
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).2
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1).2
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).1
  · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).2

theorem pivot0_sound : Proves 0 8 pivot0 :=
  prove_step (t:=0) (n:=7) (cap:=cap0) (more:=pivot1) (by decide)
    (fun p a => rfl) caps0 pivot1_sound
end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.pivot0_sound
