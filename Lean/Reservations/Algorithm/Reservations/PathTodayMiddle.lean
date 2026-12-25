import Reservations.PathTodayArithmetic

/-!
# §6.7. Intermediate incidence rate

Use weight qE for a second comparison. Since qE·θ ≤ 0.048, one
shared link pays one actual terminal contact and two pay two. At this
rate the coefficient of z in the bound for failed tests is negative
even if every dense edge failed.
-/
namespace Reservations.Bands.Region.Schedule
set_option maxHeartbeats 3000000

def MiddleTest (t m p k z F D : Nat) : Prop :=
  let a := t-p-2*k
  209*F+428*shiftedMarks t m p k+44*(a+k)+48*D ≤
    160*p+1160*a+1204*(k-1)+63*m+266*z

theorem middle_limits {t m p k z F D b : Nat} (hk : 1 ≤ k) (hp : p+2*k ≤ t)
    (hm : m ≤ t) (he : m = t → t%2 = 0) (hf : F ≤ D) (hd : D = z+2*(t-p-2*k+k)+b)
    (hl : ¬ lowInequality t m p k z F)
    (hc : ¬ ShiftedTest t m p k z F D)
    (hb : ¬ MiddleTest t m p k z F D) :
    t ≤ 8+2*b ∧ (m < t → t ≤ 6+2*b) ∧ (m+2 ≤ t → t ≤ 5+2*b) ∧
      (m = 0 → t ≤ 5+2*b) := by
  let a := t-p-2*k
  let c := shiftedMarks t m p k
  have hB : 160*p+1160*a+1204*(k-1)+63*m+266*z <
      209*F+428*c+44*(a+k)+48*D := Nat.lt_of_not_ge hb
  have h₀ : c ≤ m := Nat.min_le_left _ _
  have h₁ : c ≤ a+(k-1)+(2+m-t) := Nat.min_le_right _ _
  have ha : t = a+p+2*k := by unfold a; omega
  change D = z+2*(a+k)+b at hd
  have h : 160*p+602*a+646*(k-1)+63*m+9*z < 428*c+558+257*b := by omega
  have hL : 1600*p+11600*a+12040*(k-1)+630*m+727*z <
      2090*F+4280*c+145*(a+k) := Nat.lt_of_not_ge hl
  have hL' : 1600*p+7275*a+7715*(k-1)+630*m <1363*z+4280*c+4325+2090*b := by omega
  have hC : 160*p+1032*a+1046*(k-1)+63*m+656*z <
      209*F+428*c+167*D+158 := Nat.lt_of_not_ge hc
  have hC' : 160*p+280*a+294*(k-1)+63*m+280*z <428*c+910+376*b := by omega
  clear hl hb hc hB hC hL hf hd
  rcases (by omega : m = t ∨ m+1 = t ∨ m+2 ≤ t) with h'|h'|h'
  · rcases (by omega : b = 0 ∨ 1 ≤ b) with h₃|h₃
    · have h₄ := he h'; omega
    omega
  · rcases (by omega : b = 0 ∨ 1 ≤ b) with h₃|h₃
    · rcases (by omega : k ≤ 3 ∨ 4 ≤ k) with h₄|h₄ <;> omega
    omega
  omega

theorem middle_connected {t m z F : Nat} (h : ConnectedRemainder t m z F)
    (hh : ¬ MiddleTest t m 0 1 z F (z+2*(t-1))) :
    (t = 6 → m = 6) ∧ (t = 5 → z = 4 → 12 ≤ F) ∧
    (t = 4 → m = 4 → z = 3 → 6 ≤ F) := by
  unfold ConnectedRemainder at h
  unfold MiddleTest shiftedMarks at hh
  constructor
  · intro ht; subst t; omega
  constructor
  · intro ht; subst t; omega
  intro ht; subst t; omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.middle_limits
#print axioms Reservations.Bands.Region.Schedule.middle_connected
