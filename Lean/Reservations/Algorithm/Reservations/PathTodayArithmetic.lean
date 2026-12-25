import Std

/-!
# §6.7. Arithmetic after exchanging skipped end links

Each argument is for one active block. Here t is the number of
terminals, m the number of marks, p the number of isolated terminals,
k the count of nontrivial components of the heavy forest, z its
cycle excess before extracting that forest, F the total number of
failed tests, D the dense count, and b the number of interior misses.
The new test deducts a charge of 167 per cycle from the dense count.
-/
namespace Reservations.Bands.Region.Schedule
set_option maxHeartbeats 3500000

def shiftedMarks (t m p k : Nat) := min m ((t-p-2*k)+(k-1)+(2+m-t))
def lowInequality (t m p k z F : Nat) : Prop :=
  let a := t-p-2*k
  let r := shiftedMarks t m p k
  2090*F + 4280*r + 145*(a+k) ≤ 1600*p + 11600*a + 12040*(k-1) + 630*m + 727*z

def ShiftedTest (t m p k z F D : Nat) : Prop :=
  let a := t-p-2*k
  209*F+428*shiftedMarks t m p k+167*D+158 ≤
    160*p+1032*a+1046*(k-1)+63*m+656*z

def ConnectedRemainder (t m z F : Nat) :=
  (t = 3 ∧ ((m = 1 ∧ ((z = 2 ∧ 5 ≤ F) ∨ (z = 3 ∧ F = 7))) ∨
      (m = 2 ∧ 1 ≤ z ∧ z ≤ 4 ∧ 3 ≤ F ∧ (3 ≤ z → 2*z ≤ F+1)))) ∨
  (t = 4 ∧ ((m = 2 ∧ z = 3 ∧ F = 9) ∨
      (m = 3 ∧ 2 ≤ z ∧ z ≤ 5 ∧ 7 ≤ F) ∨
      (m = 4 ∧ 1 ≤ z ∧ z ≤ 3 ∧ 5 ≤ F))) ∨
  (t = 5 ∧ m = 4 ∧ 3 ≤ z ∧ z ≤ 5 ∧ 11 ≤ F) ∨
  (t = 6 ∧ ((m = 5 ∧ z = 5 ∧ F = 15) ∨
      (m = 6 ∧ 3 ≤ z ∧ z ≤ 4 ∧ 13 ≤ F)))

theorem shifted_connected {t m z F : Nat} (ht : 3 ≤ t) (hm : m ≤ t)
    (he : m = t → 2*z ≤ t+2 ∧ t%2 = 0)
    (hs : t ≤ m+1 → t+z ≤ 3*m+1)
    (credit : 1160*(t-2) < 209*F+365*m)
    (hf : F ≤ z+2*(t-1)) (hh : F ≤ 2*(t-2+z))
    (hl : ¬lowInequality t m 0 1 z F) (hd : ¬ShiftedTest t m 0 1 z F (z+2*(t-1))) :
    ConnectedRemainder t m z F := by
  have h₁ : 11600*(t-2)+727*z < 2090*F+3650*m+145*(t-1) := by
    unfold lowInequality shiftedMarks at hl
    omega
  have h₂ : 1160*(t-2)+656*z < 209*F+365*m+167*(z+2*(t-1))+128*(t-2)+158 := by
    unfold ShiftedTest shiftedMarks at hd
    omega
  clear hl hd
  have hb : t ≤ 6 := by omega
  unfold ConnectedRemainder
  rcases (by omega : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6) with rfl|rfl|rfl|rfl
  · left; refine ⟨rfl,?_⟩
    rcases (by omega : m = 1 ∨ m = 2) with rfl|rfl
    · left; refine ⟨rfl,?_⟩
      by_cases hz : z = 2
      · left; omega
      right; omega
    right; omega
  · right; left; refine ⟨rfl,?_⟩
    rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4) with rfl|rfl|rfl
    · left; omega
    · right; left; omega
    right; right; omega
  · right; right; left; omega
  right; right; right; omega

theorem shifted_limits {t m p k z F D b : Nat} (hk : 1 ≤ k) (hp : p+2*k ≤ t)
    (hm : m ≤ t) (hf : F ≤ D) (hd : D = z+2*(t-p-2*k+k)+b)
    (hl : ¬ lowInequality t m p k z F)
    (hb : ¬ ShiftedTest t m p k z F D) :
    p ≤ 5+2*b ∧ t ≤ 10+3*b ∧ z ≤ 7+2*b ∧
    (m < t → t ≤ 8+3*b ∧ z ≤ 5+2*b) ∧
    (m = 0 → t ≤ 5+2*b ∧ p ≤ 3+2*b ∧ z ≤ 3+2*b) := by
  let a := t-p-2*k
  let c := shiftedMarks t m p k
  have hL : 1600*p+11600*a+12040*(k-1)+630*m+727*z <
      2090*F+4280*c+145*(a+k) := Nat.lt_of_not_ge hl
  have hB : 160*p+1032*a+1046*(k-1)+63*m+656*z <
      209*F+428*c+167*D+158 := Nat.lt_of_not_ge hb
  have h₀ : c ≤ m := Nat.min_le_left _ _
  have h₁ : c ≤ a+(k-1)+(2+m-t) := Nat.min_le_right _ _
  have ha : t = a+p+2*k := by unfold a; omega
  change D = z+2*(a+k)+b at hd
  clear hl hb
  have hL' : 1600*p+7275*a+7715*(k-1)+630*m <1363*z+4280*c+4325+2090*b := by omega
  have hB' : 160*p+280*a+294*(k-1)+63*m+280*z <428*c+910+376*b := by omega
  have hc : 2400*p+8675*a+9185*(k-1)+945*m+37*z <6420*c+8875+3970*b := by omega
  clear hL hB hf hd hL'
  refine ⟨?_,?_,?_,?_,?_⟩
  · omega
  · rcases (by omega : m = t ∨ m+1 = t ∨ m+2 ≤ t) with h|h|h <;> omega
  · omega
  · intro h; rcases (by omega : m+1=t ∨ m+2≤t) with h'|h' <;> constructor <;> omega
  intro h; refine ⟨?_,?_,?_⟩ <;> omega

theorem ConnectedRemainder.bounds {t m z F : Nat} (hc : ConnectedRemainder t m z F) :
    1 ≤ m ∧ 3 ≤ t ∧ t ≤ 6 ∧ 1 ≤ z ∧ z ≤ 5 ∧ t ≤ m+2 ∧ (5 ≤ t → t ≤ m+1) := by
  unfold ConnectedRemainder at hc
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.shifted_connected
#print axioms Reservations.Bands.Region.Schedule.shifted_limits
#print axioms Reservations.Bands.Region.Schedule.ConnectedRemainder.bounds
