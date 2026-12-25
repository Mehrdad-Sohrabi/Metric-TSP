import Reservations.RegionalExpressions

/-!
# Packed polynomial checks for the mixed mode

Each theorem tests the full share interval, including all clipping points
and the three separate singleton thresholds.
-/
namespace Reservations.Exterior.Controls.Region
set_option maxHeartbeats 40000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 20000

private theorem mixed_1 : tests .mixed 1 = true := by decide +kernel
private theorem mixed_2 : tests .mixed 2 = true := by decide +kernel
private theorem mixed_3 : tests .mixed 3 = true := by decide +kernel
private theorem mixed_4 : tests .mixed 4 = true := by decide +kernel
private theorem mixed_5 : tests .mixed 5 = true := by decide +kernel
private theorem mixed_6 : tests .mixed 6 = true := by decide +kernel
private theorem mixed_7 : tests .mixed 7 = true := by decide +kernel
private theorem mixed_8 : tests .mixed 8 = true := by decide +kernel

theorem mixed_checked (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8) :
    tests .mixed j = true := by
  have a : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact mixed_1
  · exact mixed_2
  · exact mixed_3
  · exact mixed_4
  · exact mixed_5
  · exact mixed_6
  · exact mixed_7
  · exact mixed_8

end Reservations.Exterior.Controls.Region
