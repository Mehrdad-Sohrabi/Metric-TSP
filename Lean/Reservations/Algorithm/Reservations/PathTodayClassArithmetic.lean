import Reservations.PathTodayArithmetic

/-!
# §6.7. Integer comparisons for arbitrary many nontrivial components

Here L counts intact strings in components with at least three
terminals, and u=k−1 counts connections between nontrivial components.
The two bounds on L give independent inequalities, with opposite
coefficients for a and u. In particular the number of interior test
failures no longer appears in the bounds in terms of marks and isolates.
-/
namespace Reservations.Bands.Region.Schedule
set_option maxHeartbeats 2800000

def ClassHighTest (a m p u z F L : Nat) : Prop :=
  209*F+365*m+334*L+158 ≤ 160*p+1032*a+1046*u+489*z

def ClassMiddleTest (a m p u z F L : Nat) : Prop :=
  209*F+365*m+96*L+44*(a+u+1) ≤ 160*p+1160*a+1204*u+218*z

theorem class_limits {a m p u z F L : Nat}
    (hf : F ≤ 2*(a+p+2*u+z)) (hl : L ≤ 2*a) (hl' : L ≤ a+u+1)
    (hn : ¬ ClassHighTest a m p u z F L) :
    210*u+71*z < 54*a+258*p+365*m+158 ∧
    280*a+71*z < 124*u+258*p+365*m+492 ∧
    52*u+23*z < 87*p+122*m+71 ∧
    u ≤ 2*p+3*m+1 ∧ a ≤ 2*p+3*m+2 ∧ z ≤ 4*p+6*m+3 ∧
    a+p+2*u+2 ≤ 6*p+8*m+7 := by
  unfold ClassHighTest at hn
  have h₁ : 210*u+71*z < 54*a+258*p+365*m+158 := by omega
  have h₂ : 280*a+71*z < 124*u+258*p+365*m+492 := by omega
  clear hf hl hl' hn
  refine ⟨h₁,h₂,?_,?_,?_,?_,?_⟩ <;> omega

theorem class_unmarked {a u z F L : Nat}
    (hf : F ≤ 2*(a+0+2*u+z)) (hl : L ≤ 2*a) (hl' : L ≤ a+u+1)
    (hu : 1 ≤ u) (hc : 1160*a+1204*u < 209*F) :
    ClassHighTest a 0 0 u z F L := by
  apply Classical.byContradiction
  intro h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := class_limits hf hl hl' h
  have : u = 1 := by omega
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with h|h|h <;> omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.class_limits
#print axioms Reservations.Bands.Region.Schedule.class_unmarked
