import Reservations.RegionalExpressions

/-!
# Packed polynomial checks for the high mode

Each theorem tests the full share interval, including all clipping points
and the three separate singleton thresholds.
-/
namespace Reservations.Exterior.Controls.Region
set_option maxHeartbeats 40000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 20000

private theorem high_1 : tests .high 1 = true := by decide +kernel
private theorem high_2 : tests .high 2 = true := by decide +kernel
private theorem high_3 : tests .high 3 = true := by decide +kernel
private theorem high_4 : tests .high 4 = true := by decide +kernel
private theorem high_5 : tests .high 5 = true := by decide +kernel
private theorem high_6 : tests .high 6 = true := by decide +kernel
private theorem high_7 : tests .high 7 = true := by decide +kernel
private theorem high_8 : tests .high 8 = true := by decide +kernel

theorem high_checked (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8) :
    tests .high j = true := by
  have a : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact high_1
  · exact high_2
  · exact high_3
  · exact high_4
  · exact high_5
  · exact high_6
  · exact high_7
  · exact high_8

end Reservations.Exterior.Controls.Region
