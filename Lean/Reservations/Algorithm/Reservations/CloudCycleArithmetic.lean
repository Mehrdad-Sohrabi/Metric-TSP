import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bounds on the remaining heavy-cycle profiles

All inequalities here are rational linear inequalities. The variables
are the spare terminal count, heavy component count, cycle rank, number
of marked isolates, live and charged string counts, and terminal main
contacts. The extra unit accounts for a single heavy component.
-/
namespace Reservations.Bands.Region.Schedule
set_option maxHeartbeats 3500000

def stopExcess (k z y L : ℝ) :=
  0.20812*min (2*z-y) (2*k+z-2*y) +
  0.0573*min (2*z-y) (2*k-2*L-2*y)

def pressureGain (z L Q : ℝ) := max 0
  (max (0.218*z - 0.044*L - 0.096*Q)
    (max (0.3452*z - 0.0688*L - 0.208*Q) (0.489*z - 0.158*L - 0.334*Q)))

theorem cycle_arithmetic {a k z i L Q y d f : ℝ}
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hf : 0 ≤ f) (live : L ≤ a+y+d) (charged : Q ≤ L)
    (bad : pressureGain z L Q + 0.31461*a + 0.239972*k + 0.015792*i <
      0.259072 + 0.116013*(k-1) + stopExcess k z y L +
        0.06862*(a+2*k) + 0.03796*L + f) :
    a + 0.086*i < 2.872*k + 0.784 + 0.347*d + 5.476*f ∧
    z + 0.094*i < 3.245*k + 0.854 + 1.467*d + 5.963*f ∧
    a + z + 0.169*i < 5.844*k + 1.537 + 1.642*d + 10.74*f := by
  have first : 0.218*z - 0.044*L - 0.096*Q ≤ pressureGain z L Q :=
    (le_max_left _ _).trans (le_max_right _ _)
  have second : 0.3452*z - 0.0688*L - 0.208*Q ≤ pressureGain z L Q :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have third : 0.489*z - 0.158*L - 0.334*Q ≤ pressureGain z L Q :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  unfold stopExcess at bad
  have u := min_le_left (2*z-y) (2*k+z-2*y)
  have v := min_le_right (2*z-y) (2*k+z-2*y)
  have w := min_le_right (2*z-y) (2*k-2*L-2*y)
  refine ⟨?_,?_,?_⟩
  · linarith only [hk,hi,hy,hd,hf,live,charged,bad,first,u,v,w]
  · linarith only [hk,hi,hy,hd,hf,live,charged,bad,second,third,v,w]
  linarith only [hk,hi,hy,hd,hf,live,charged,bad,first,second,v,w]


/-- Scaled integer consequences. These retain the number of marked
isolates even when the number of unmarked isolates is not bounded. -/
def narrowCycles (a : ℤ) (k z i p : ℕ) : Prop :=
  let d : ℤ := if k = 1 then 1 else 0
  let f : ℤ := if p = 2 then 1 else 0
  1000*a + 86*i < 2872*k + 784 + 347*d + 680*f ∧
  1000*(z:ℤ) + 94*i < 3245*k + 854 + 1467*d + 740*f ∧
  1000*(a+z) + 169*i < 5844*k + 1537 + 1642*d + 1332*f

theorem narrow_of_arithmetic {a : ℤ} {k z i p L Q y : ℕ}
    (live : (L:ℝ) ≤ a+(y:ℝ)+(if k=1 then 1 else 0))
    (charged : Q ≤ L)
    (bad : pressureGain z L Q + 0.31461*(a:ℝ) + 0.239972*k + 0.015792*i <
      0.259072 + 0.116013*((k:ℝ)-1) + stopExcess k z y L +
        0.06862*((a:ℝ)+2*k) + 0.03796*L + (if p=2 then 0.124 else 0)) :
    narrowCycles a k z i p := by
  obtain ⟨ha,hz,hs⟩ := cycle_arithmetic (Nat.cast_nonneg k) (Nat.cast_nonneg i)
    (Nat.cast_nonneg y) (by split <;> norm_num) (by split <;> norm_num) live
    (Nat.cast_le.mpr charged) bad
  unfold narrowCycles
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    split_ifs at ha ⊢ <;> linarith only [ha]
  · apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    split_ifs at hz ⊢ <;> linarith only [hz]
  apply (Int.cast_lt (R:=ℝ)).mp
  push_cast
  split_ifs at hs ⊢ <;> linarith only [hs]

theorem narrowCycles.size {a : ℤ} {k z i p : ℕ} (h : narrowCycles a k z i p)
    (hk : 1 ≤ k) (ha : 0 ≤ a) (hp : 2 ≤ p) :
    a ≤ 3*(k:ℤ)+1 ∧ 4*z ≤ 13*k+11 ∧
    a+z ≤ 6*(k:ℤ)+4 ∧ (k=1 → a ≤ 4 ∧ z ≤ 6 ∧ a+z ≤ 10 ∧ (3 ≤ p → z ≤ 5 ∧ a+z ≤ 9)) := by
  unfold narrowCycles at h
  dsimp only at h
  split_ifs at h <;> omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.narrow_of_arithmetic
#print axioms Reservations.Bands.Region.Schedule.narrowCycles.size
