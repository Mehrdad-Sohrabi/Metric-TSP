import Reservations.PathLowPressure

/-!
# Residual cases with one heavy component and no isolated terminals
The low-rate bound and the integer trial test leave at most ten
terminals, even if the ordinary strings have arbitrary lengths.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

/-- The only possible positive integer parameters for a three-terminal
block. Additional constraints on the number of failed links are retained
by the trial and low-rate tests. -/
def ThreeCases (m z F : ℕ) : Prop :=
  (m = 0 ∧ 3 ≤ z ∧ z ≤ 5 ∧ F = z+4) ∨
  (m = 1 ∧ 2 ≤ z ∧ z ≤ 8 ∧ 5 ≤ F ∧ F ≤ z+4 ∧ (7 ≤ z → F = z+4)) ∨
  (m = 2 ∧ 1 ≤ z ∧ z ≤ 4 ∧ 3 ≤ F ∧ F ≤ z+4)

def ConnectedCases (t m z F : ℕ) : Prop :=
  3 ≤ t ∧ t ≤ 10 ∧ z ≤ 17 ∧
    (t = 3 → ThreeCases m z F) ∧
    (4 ≤ t → 1 ≤ m ∧ z ≥ 1) ∧
    (5 ≤ t → t ≤ m+2 ∧ z ≥ 3) ∧
    (8 ≤ t → m+1 = t ∧ z ≥ 11)

theorem connected_cases {t m z F : ℕ} (ht : 3 ≤ t) (hm : m ≤ t)
    (he : m = t → 2*z ≤ t+2 ∧ t%2 = 0)
    (hs : t ≤ m+1 → t+z ≤ 3*m+1)
    (hf : F ≤ z+2*(t-1)) (hh : F ≤ 2*(t-2+z))
    (hl : ¬LowTest t m 0 1 z F) (hd : ¬TrialTest t m 0 1 z F (z+2*(t-1))) :
    ConnectedCases t m z F := by
  have h₁ : 11600*(t-2)+727*z < 2090*F+3650*m+145*(t-1) := by
    unfold LowTest contactMarks at hl
    omega
  have h₂ : 1160*(t-2)+489*z < 209*F+365*m+167*(z+2*(t-1))+128*(t-2)+158 := by
    unfold TrialTest contactMarks at hd
    omega
  have h₃ : 1160*(t-2) < 209*F+365*m := by
    unfold TrialTest contactMarks at hd
    omega
  clear hl hd
  refine ⟨ht,?_,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · intro h
    unfold ThreeCases
    by_cases hm₀ : m = 0
    · left; omega
    right
    by_cases hm₁ : m = 1
    · left;omega
    right;omega
  · omega
  · omega
  · omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.connected_cases
