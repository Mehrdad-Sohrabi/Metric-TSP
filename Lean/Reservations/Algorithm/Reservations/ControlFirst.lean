import Reservations.RegionalExpressions

/-!
# Packed polynomial checks for the first mode

Each theorem tests the full share interval, including all clipping points
and the three separate singleton thresholds.
-/
namespace Reservations.Exterior.Controls.Region
set_option maxHeartbeats 40000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 20000

private theorem first_1 : tests .first 1 = true := by decide +kernel
private theorem first_2 : tests .first 2 = true := by decide +kernel
private theorem first_3 : tests .first 3 = true := by decide +kernel
private theorem first_4 : tests .first 4 = true := by decide +kernel
private theorem first_5 : tests .first 5 = true := by decide +kernel
private theorem first_6 : tests .first 6 = true := by decide +kernel
private theorem first_7 : tests .first 7 = true := by decide +kernel
private theorem first_8 : tests .first 8 = true := by decide +kernel

theorem first_checked (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8) :
    tests .first j = true := by
  have a : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact first_1
  · exact first_2
  · exact first_3
  · exact first_4
  · exact first_5
  · exact first_6
  · exact first_7
  · exact first_8

end Reservations.Exterior.Controls.Region
