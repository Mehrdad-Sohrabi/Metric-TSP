import Reservations.PathTodayArithmetic

/-!
# §6.7. The unmarked case without interior misses

The shifted comparison and low-rate comparison leave only blocks with
two nonisolated terminals. If every multi-string two-pole case is paid,
the remaining profile has one string, two isolates and both end tests
missing.
-/
namespace Reservations.Bands.Region.Schedule
set_option maxHeartbeats 3000000

theorem no_marks_limits {t p k z F D : Nat} (hk : 1 ≤ k) (hp : p+2*k ≤ t)
    (ht : 4 ≤ t) (hf : F ≤ D) (hd : D = z+2*(t-p-2*k+k))
    (hl : ¬ lowInequality t 0 p k z F)
    (hb : ¬ ShiftedTest t 0 p k z F D) :
    k = 1 ∧ t = p+2 ∧
      ((p = 2 ∧ z ≤ 2 ∧ 2 ≤ F ∧ (z = 0 → F = 2)) ∨
      (p = 3 ∧ z = 1 ∧ F = 3)) := by
  have he := shifted_limits hk hp (Nat.zero_le t) hf (b:=0) hd hl hb
  obtain ⟨h₁,h₂,h₃⟩ := he.2.2.2.2 rfl
  clear he
  unfold lowInequality shiftedMarks at hl
  unfold ShiftedTest shiftedMarks at hb
  rcases (by omega : k = 1 ∨ k = 2) with h|h <;> omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.no_marks_limits
