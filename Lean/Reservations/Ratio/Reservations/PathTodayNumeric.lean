import Reservations.PathTodayMiddle
import Reservations.PathNullity

/-! # §6.7. Integer tests imply the corresponding real inequalities. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
set_option maxHeartbeats 2400000

theorem shifted_numeric {t m p k z F D : ℕ} (hk : 1 ≤ k) (hp : p+2*k ≤ t)
    (h : ShiftedTest t m p k z F D) :
    let a := (t:ℝ)-p-2*k
    let r := min (m:ℝ) (a+k-1+max 0 (2+(m:ℝ)-t))
    0.209*F + 0.428*r + 0.167*D + 0.158 ≤
      0.160*p + 1.032*a + 1.046*((k:ℝ)-1) + 0.063*m + 0.656*z := by
  let a := t-p-2*k
  let c := shiftedMarks t m p k
  have ha : (a:ℝ) = t-(p:ℝ)-2*k := by
    unfold a
    rw [Nat.cast_sub (show 2*k ≤ t-p by omega),Nat.cast_sub (show p ≤ t by omega)]
    push_cast
    rfl
  have he : (↑(2+m-t:ℕ):ℝ) = max 0 (2+(m:ℝ)-t) := by
    rcases le_total t (2+m) with h|h
    · rw [Nat.cast_sub h,max_eq_right]
      · push_cast;ring
      · exact sub_nonneg.mpr (by exact_mod_cast h)
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left]
    exact sub_nonpos.mpr (by exact_mod_cast h)
  have hc : (c:ℝ) = min (m:ℝ) ((t:ℝ)-p-2*k+k-1+max 0 (2+(m:ℝ)-t)) := by
    change ((min m (a+(k-1)+(2+m-t)):ℕ):ℝ) = _
    rw [Nat.cast_min,Nat.cast_add,Nat.cast_add,he,ha,Nat.cast_sub hk,Nat.cast_one,← add_sub_assoc]
  have hv : 209*(F:ℝ)+428*(c:ℝ)+167*(D:ℝ)+158 ≤
      160*(p:ℝ)+1032*(a:ℝ)+1046*↑(k-1:ℕ)+63*(m:ℝ)+656*(z:ℝ) := by
    unfold ShiftedTest at h
    exact_mod_cast h
  rw [hc,ha,Nat.cast_sub hk,Nat.cast_one] at hv
  dsimp only
  linarith only [hv]

theorem middle_numeric {t m p k z F D : ℕ} (hk : 1 ≤ k) (hp : p+2*k ≤ t)
    (h : MiddleTest t m p k z F D) :
    let a := (t:ℝ)-p-2*k
    let r := min (m:ℝ) (a+k-1+max 0 (2+(m:ℝ)-t))
    0.209*F + 0.428*r + 0.044*(a+k) + 0.048*D ≤
      0.160*p + 1.160*a + 1.204*((k:ℝ)-1) + 0.063*m + 0.266*z := by
  let a := t-p-2*k
  let c := shiftedMarks t m p k
  have ha : (a:ℝ) = t-(p:ℝ)-2*k := by
    unfold a
    rw [Nat.cast_sub (show 2*k ≤ t-p by omega),Nat.cast_sub (show p ≤ t by omega)]
    push_cast
    rfl
  have he : (↑(2+m-t:ℕ):ℝ) = max 0 (2+(m:ℝ)-t) := by
    rcases le_total t (2+m) with h|h
    · rw [Nat.cast_sub h,max_eq_right]
      · push_cast;ring
      · exact sub_nonneg.mpr (by exact_mod_cast h)
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left]
    exact sub_nonpos.mpr (by exact_mod_cast h)
  have hc : (c:ℝ) = min (m:ℝ) ((t:ℝ)-p-2*k+k-1+max 0 (2+(m:ℝ)-t)) := by
    change ((min m (a+(k-1)+(2+m-t)):ℕ):ℝ) = _
    rw [Nat.cast_min,Nat.cast_add,Nat.cast_add,he,ha,Nat.cast_sub hk,Nat.cast_one,← add_sub_assoc]
  have hv : 209*(F:ℝ)+428*(c:ℝ)+44*((a:ℝ)+k)+48*(D:ℝ) ≤
      160*(p:ℝ)+1160*(a:ℝ)+1204*↑(k-1:ℕ)+63*(m:ℝ)+266*(z:ℝ) := by
    unfold MiddleTest at h
    exact_mod_cast h
  rw [hc,ha,Nat.cast_sub hk,Nat.cast_one] at hv
  dsimp only
  linarith only [hv]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.shifted_numeric
#print axioms Reservations.Bands.Region.Schedule.middle_numeric
