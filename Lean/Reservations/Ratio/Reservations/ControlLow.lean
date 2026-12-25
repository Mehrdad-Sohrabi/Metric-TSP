import Reservations.RegionalExpressions

/-!
# Packed polynomial checks for the low mode

Each theorem tests the full share interval, including all clipping points
and the three separate singleton thresholds.
-/
namespace Reservations.Exterior.Controls.Region
set_option maxHeartbeats 40000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 20000

private theorem low_1 : tests .low 1 = true := by decide +kernel
private theorem low_2 : tests .low 2 = true := by decide +kernel
private theorem low_3 : tests .low 3 = true := by decide +kernel
private theorem low_4 : tests .low 4 = true := by decide +kernel
private theorem low_5 : tests .low 5 = true := by decide +kernel
private theorem low_6 : tests .low 6 = true := by decide +kernel
private theorem low_7 : tests .low 7 = true := by decide +kernel
private theorem low_8 : tests .low 8 = true := by decide +kernel

theorem low_checked (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8) :
    tests .low j = true := by
  have a : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact low_1
  · exact low_2
  · exact low_3
  · exact low_4
  · exact low_5
  · exact low_6
  · exact low_7
  · exact low_8

end Reservations.Exterior.Controls.Region
