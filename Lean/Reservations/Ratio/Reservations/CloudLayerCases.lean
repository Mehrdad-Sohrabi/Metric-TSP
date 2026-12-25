import Std

/-! # End payments for the last three acyclic profiles

The first comparison uses the old layer coefficients, in order to
invoke the geometric restriction only at a layer already known to be
tight. The second comparison is for *every* layer in the same block.
Its integer fee is in thousandths. -/

namespace Reservations.Bands.Region.Schedule.Orientation
set_option maxHeartbeats 4000000

/-- The residual possibilities for the two block counts and their layer fee. -/
def feeProfile (k d fee : Int) : Prop :=
  (k = 3 ∧ d = 1 ∧ fee = 1212) ∨
  (k = 4 ∧ d = 1 ∧ fee = 1996) ∨
  (k = 5 ∧ d = 2 ∧ fee = 2424)

theorem risk_profile {k d m j s : Int}
    (hk : 2 ≤ k) (ke : k ≤ 9) (hd : 1 ≤ d)
    (hm : 0 ≤ m) (hj : 0 ≤ j) (r : 2*(m+k)-j ≤ 3*s)
    (strong : 3*d+4 ≤ 2*k+m+j)
    (bad : 239220*k-258320-117000*d < 292*(712*k-144*m-356*j-282*s)) :
    ∃ fee, feeProfile k d fee := by
  have left : 86212*k+96944*m+76504*j-117000*d < 258320 := by omega
  have : k = 3 ∧ d = 1 ∨ k = 4 ∧ d = 1 ∨ k = 5 ∧ d = 2 := by
    have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases cases with h|h|h|h|h|h|h|h <;> try omega
    all_goals
      have few : m+j ≤ 1 := by omega
      rcases (show m+j = 0 ∨ m+j = 1 by omega) with low|low <;> omega
  rcases this with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩
  · exact ⟨1212,.inl ⟨h,g,rfl⟩⟩
  · exact ⟨1996,.inr (.inl ⟨h,g,rfl⟩)⟩
  exact ⟨2424,.inr (.inr ⟨h,g,rfl⟩)⟩

/-- The extra 0.002 of second rank and 0.070 of marked-isolate rebate
are used together. A non-risk layer need not obey the stronger count. -/
theorem rank_profile {k d m j s v fee : Int}
    (shape : feeProfile k d fee) (hm : 0 ≤ m) (hj : 0 ≤ j)
    (hv : 0 ≤ v) (r : 2*(m+k)-j ≤ 3*s+2*v)
    (strong : 239220*k-258320-117000*d <
      292*(712*k-144*m-356*j-856*v-282*s) → 3*d+4 ≤ 2*k+m+j) :
    712*k-74*m-356*j-856*v-284*s ≤ fee := by
  rcases shape with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> try omega
  by_cases none : m = 0 <;> omega

end Reservations.Bands.Region.Schedule.Orientation
#print axioms Reservations.Bands.Region.Schedule.Orientation.risk_profile
#print axioms Reservations.Bands.Region.Schedule.Orientation.rank_profile
