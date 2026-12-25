import Reservations.Numeric.E11V096
import Reservations.Numeric.E11V112
import Reservations.Numeric.E11V120
import Reservations.Numeric.E11V128
import Reservations.Numeric.E11V136
import Reservations.Numeric.E11V144
import Reservations.Numeric.E11V152
import Reservations.Numeric.E11V160
import Reservations.Numeric.E11V168
import Reservations.Numeric.E11V176
import Reservations.Numeric.E11V184
import Reservations.UltraData11
import Reservations.UltraPairing
import Reservations.UltraSegments

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean11_096_a4 : check data11 dataPacked11 96 (Count.a4 96) = true := numeric_to_check (Count.a4 96) Numeric.ok_11_096_a4 (by decide +kernel) (by rfl)
private theorem mean11_096_a3 : check data11 dataPacked11 96 (Count.a3 96) = true := numeric_to_check (Count.a3 96) Numeric.ok_11_096_a3 (by decide +kernel) (by rfl)
private theorem mean11_096_a2 : check data11 dataPacked11 96 (Count.a2 96) = true := numeric_to_check (Count.a2 96) Numeric.ok_11_096_a2 (by decide +kernel) (by rfl)
private theorem mean11_096_a1 : check data11 dataPacked11 96 (Count.a1 96) = true := numeric_to_check (Count.a1 96) Numeric.ok_11_096_a1 (by decide +kernel) (by rfl)

private theorem mean11_096 : core data11 dataPacked11 96 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_096_a4 ?_
  refine accept mean11_096_a3 ?_
  refine accept mean11_096_a2 ?_
  refine accept mean11_096_a1 ?_
  simp

private theorem mean11_097_a4 : check data11 dataPacked11 97 (Count.a4 97) = true := numeric_to_check (Count.a4 97) Numeric.ok_11_097_a4 (by decide +kernel) (by rfl)
private theorem mean11_097_a3 : check data11 dataPacked11 97 (Count.a3 97) = true := numeric_to_check (Count.a3 97) Numeric.ok_11_097_a3 (by decide +kernel) (by rfl)
private theorem mean11_097_a2 : check data11 dataPacked11 97 (Count.a2 97) = true := numeric_to_check (Count.a2 97) Numeric.ok_11_097_a2 (by decide +kernel) (by rfl)
private theorem mean11_097_a1 : check data11 dataPacked11 97 (Count.a1 97) = true := numeric_to_check (Count.a1 97) Numeric.ok_11_097_a1 (by decide +kernel) (by rfl)

private theorem mean11_097 : core data11 dataPacked11 97 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_097_a4 ?_
  refine accept mean11_097_a3 ?_
  refine accept mean11_097_a2 ?_
  refine accept mean11_097_a1 ?_
  simp

private theorem mean11_098_a4 : check data11 dataPacked11 98 (Count.a4 98) = true := numeric_to_check (Count.a4 98) Numeric.ok_11_098_a4 (by decide +kernel) (by rfl)
private theorem mean11_098_a3 : check data11 dataPacked11 98 (Count.a3 98) = true := numeric_to_check (Count.a3 98) Numeric.ok_11_098_a3 (by decide +kernel) (by rfl)
private theorem mean11_098_a2 : check data11 dataPacked11 98 (Count.a2 98) = true := numeric_to_check (Count.a2 98) Numeric.ok_11_098_a2 (by decide +kernel) (by rfl)
private theorem mean11_098_a1 : check data11 dataPacked11 98 (Count.a1 98) = true := numeric_to_check (Count.a1 98) Numeric.ok_11_098_a1 (by decide +kernel) (by rfl)

private theorem mean11_098 : core data11 dataPacked11 98 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_098_a4 ?_
  refine accept mean11_098_a3 ?_
  refine accept mean11_098_a2 ?_
  refine accept mean11_098_a1 ?_
  simp

private theorem mean11_099_a4 : check data11 dataPacked11 99 (Count.a4 99) = true := numeric_to_check (Count.a4 99) Numeric.ok_11_099_a4 (by decide +kernel) (by rfl)
private theorem mean11_099_a3 : check data11 dataPacked11 99 (Count.a3 99) = true := numeric_to_check (Count.a3 99) Numeric.ok_11_099_a3 (by decide +kernel) (by rfl)
private theorem mean11_099_a2 : check data11 dataPacked11 99 (Count.a2 99) = true := numeric_to_check (Count.a2 99) Numeric.ok_11_099_a2 (by decide +kernel) (by rfl)
private theorem mean11_099_a1 : check data11 dataPacked11 99 (Count.a1 99) = true := numeric_to_check (Count.a1 99) Numeric.ok_11_099_a1 (by decide +kernel) (by rfl)

private theorem mean11_099 : core data11 dataPacked11 99 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_099_a4 ?_
  refine accept mean11_099_a3 ?_
  refine accept mean11_099_a2 ?_
  refine accept mean11_099_a1 ?_
  simp

private theorem mean11_100_a4 : check data11 dataPacked11 100 (Count.a4 100) = true := numeric_to_check (Count.a4 100) Numeric.ok_11_100_a4 (by decide +kernel) (by rfl)
private theorem mean11_100_a3 : check data11 dataPacked11 100 (Count.a3 100) = true := numeric_to_check (Count.a3 100) Numeric.ok_11_100_a3 (by decide +kernel) (by rfl)
private theorem mean11_100_a2 : check data11 dataPacked11 100 (Count.a2 100) = true := numeric_to_check (Count.a2 100) Numeric.ok_11_100_a2 (by decide +kernel) (by rfl)
private theorem mean11_100_b4 : check data11 dataPacked11 100 (Count.b4 100) = true := numeric_to_check (Count.b4 100) Numeric.ok_11_100_b4 (by decide +kernel) (by rfl)
private theorem mean11_100_b3 : check data11 dataPacked11 100 (Count.b3 100) = true := numeric_to_check (Count.b3 100) Numeric.ok_11_100_b3 (by decide +kernel) (by rfl)
private theorem mean11_100_b2 : check data11 dataPacked11 100 (Count.b2 100) = true := numeric_to_check (Count.b2 100) Numeric.ok_11_100_b2 (by decide +kernel) (by rfl)

private theorem mean11_100 : core data11 dataPacked11 100 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_100_a4 ?_
  refine accept mean11_100_a3 ?_
  refine accept mean11_100_a2 ?_
  refine accept mean11_100_b4 ?_
  refine accept mean11_100_b3 ?_
  refine accept mean11_100_b2 ?_
  simp

private theorem mean11_101_a4 : check data11 dataPacked11 101 (Count.a4 101) = true := numeric_to_check (Count.a4 101) Numeric.ok_11_101_a4 (by decide +kernel) (by rfl)
private theorem mean11_101_a3 : check data11 dataPacked11 101 (Count.a3 101) = true := numeric_to_check (Count.a3 101) Numeric.ok_11_101_a3 (by decide +kernel) (by rfl)
private theorem mean11_101_a2 : check data11 dataPacked11 101 (Count.a2 101) = true := numeric_to_check (Count.a2 101) Numeric.ok_11_101_a2 (by decide +kernel) (by rfl)
private theorem mean11_101_b4 : check data11 dataPacked11 101 (Count.b4 101) = true := numeric_to_check (Count.b4 101) Numeric.ok_11_101_b4 (by decide +kernel) (by rfl)
private theorem mean11_101_b3 : check data11 dataPacked11 101 (Count.b3 101) = true := numeric_to_check (Count.b3 101) Numeric.ok_11_101_b3 (by decide +kernel) (by rfl)
private theorem mean11_101_b2 : check data11 dataPacked11 101 (Count.b2 101) = true := numeric_to_check (Count.b2 101) Numeric.ok_11_101_b2 (by decide +kernel) (by rfl)

private theorem mean11_101 : core data11 dataPacked11 101 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_101_a4 ?_
  refine accept mean11_101_a3 ?_
  refine accept mean11_101_a2 ?_
  refine accept mean11_101_b4 ?_
  refine accept mean11_101_b3 ?_
  refine accept mean11_101_b2 ?_
  simp

private theorem mean11_102_a4 : check data11 dataPacked11 102 (Count.a4 102) = true := numeric_to_check (Count.a4 102) Numeric.ok_11_102_a4 (by decide +kernel) (by rfl)
private theorem mean11_102_a3 : check data11 dataPacked11 102 (Count.a3 102) = true := numeric_to_check (Count.a3 102) Numeric.ok_11_102_a3 (by decide +kernel) (by rfl)
private theorem mean11_102_a2 : check data11 dataPacked11 102 (Count.a2 102) = true := numeric_to_check (Count.a2 102) Numeric.ok_11_102_a2 (by decide +kernel) (by rfl)
private theorem mean11_102_b4 : check data11 dataPacked11 102 (Count.b4 102) = true := numeric_to_check (Count.b4 102) Numeric.ok_11_102_b4 (by decide +kernel) (by rfl)
private theorem mean11_102_b3 : check data11 dataPacked11 102 (Count.b3 102) = true := numeric_to_check (Count.b3 102) Numeric.ok_11_102_b3 (by decide +kernel) (by rfl)
private theorem mean11_102_b2 : check data11 dataPacked11 102 (Count.b2 102) = true := numeric_to_check (Count.b2 102) Numeric.ok_11_102_b2 (by decide +kernel) (by rfl)

private theorem mean11_102 : core data11 dataPacked11 102 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_102_a4 ?_
  refine accept mean11_102_a3 ?_
  refine accept mean11_102_a2 ?_
  refine accept mean11_102_b4 ?_
  refine accept mean11_102_b3 ?_
  refine accept mean11_102_b2 ?_
  simp

private theorem mean11_103_a4 : check data11 dataPacked11 103 (Count.a4 103) = true := numeric_to_check (Count.a4 103) Numeric.ok_11_103_a4 (by decide +kernel) (by rfl)
private theorem mean11_103_a3 : check data11 dataPacked11 103 (Count.a3 103) = true := numeric_to_check (Count.a3 103) Numeric.ok_11_103_a3 (by decide +kernel) (by rfl)
private theorem mean11_103_a2 : check data11 dataPacked11 103 (Count.a2 103) = true := numeric_to_check (Count.a2 103) Numeric.ok_11_103_a2 (by decide +kernel) (by rfl)
private theorem mean11_103_b4 : check data11 dataPacked11 103 (Count.b4 103) = true := numeric_to_check (Count.b4 103) Numeric.ok_11_103_b4 (by decide +kernel) (by rfl)
private theorem mean11_103_b3 : check data11 dataPacked11 103 (Count.b3 103) = true := numeric_to_check (Count.b3 103) Numeric.ok_11_103_b3 (by decide +kernel) (by rfl)
private theorem mean11_103_b2 : check data11 dataPacked11 103 (Count.b2 103) = true := numeric_to_check (Count.b2 103) Numeric.ok_11_103_b2 (by decide +kernel) (by rfl)

private theorem mean11_103 : core data11 dataPacked11 103 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_103_a4 ?_
  refine accept mean11_103_a3 ?_
  refine accept mean11_103_a2 ?_
  refine accept mean11_103_b4 ?_
  refine accept mean11_103_b3 ?_
  refine accept mean11_103_b2 ?_
  simp

theorem spanE11V096 : Segment data11 dataPacked11 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean11_096)
  (single mean11_097))
  (join 98 1 1
  (single mean11_098)
  (single mean11_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean11_100)
  (single mean11_101))
  (join 102 1 1
  (single mean11_102)
  (single mean11_103))))


private theorem mean11_112_a4 : check data11 dataPacked11 112 (Count.a4 112) = true := numeric_to_check (Count.a4 112) Numeric.ok_11_112_a4 (by decide +kernel) (by rfl)
private theorem mean11_112_a3 : check data11 dataPacked11 112 (Count.a3 112) = true := numeric_to_check (Count.a3 112) Numeric.ok_11_112_a3 (by decide +kernel) (by rfl)
private theorem mean11_112_a2 : check data11 dataPacked11 112 (Count.a2 112) = true := numeric_to_check (Count.a2 112) Numeric.ok_11_112_a2 (by decide +kernel) (by rfl)
private theorem mean11_112_b4 : check data11 dataPacked11 112 (Count.b4 112) = true := numeric_to_check (Count.b4 112) Numeric.ok_11_112_b4 (by decide +kernel) (by rfl)
private theorem mean11_112_b3 : check data11 dataPacked11 112 (Count.b3 112) = true := numeric_to_check (Count.b3 112) Numeric.ok_11_112_b3 (by decide +kernel) (by rfl)
private theorem mean11_112_b2 : check data11 dataPacked11 112 (Count.b2 112) = true := numeric_to_check (Count.b2 112) Numeric.ok_11_112_b2 (by decide +kernel) (by rfl)

private theorem mean11_112 : core data11 dataPacked11 112 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_112_a4 ?_
  refine accept mean11_112_a3 ?_
  refine accept mean11_112_a2 ?_
  refine accept mean11_112_b4 ?_
  refine accept mean11_112_b3 ?_
  refine accept mean11_112_b2 ?_
  simp

private theorem mean11_113_a4 : check data11 dataPacked11 113 (Count.a4 113) = true := numeric_to_check (Count.a4 113) Numeric.ok_11_113_a4 (by decide +kernel) (by rfl)
private theorem mean11_113_a3 : check data11 dataPacked11 113 (Count.a3 113) = true := numeric_to_check (Count.a3 113) Numeric.ok_11_113_a3 (by decide +kernel) (by rfl)
private theorem mean11_113_a2 : check data11 dataPacked11 113 (Count.a2 113) = true := numeric_to_check (Count.a2 113) Numeric.ok_11_113_a2 (by decide +kernel) (by rfl)
private theorem mean11_113_b4 : check data11 dataPacked11 113 (Count.b4 113) = true := numeric_to_check (Count.b4 113) Numeric.ok_11_113_b4 (by decide +kernel) (by rfl)
private theorem mean11_113_b3 : check data11 dataPacked11 113 (Count.b3 113) = true := numeric_to_check (Count.b3 113) Numeric.ok_11_113_b3 (by decide +kernel) (by rfl)
private theorem mean11_113_b2 : check data11 dataPacked11 113 (Count.b2 113) = true := numeric_to_check (Count.b2 113) Numeric.ok_11_113_b2 (by decide +kernel) (by rfl)

private theorem mean11_113 : core data11 dataPacked11 113 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_113_a4 ?_
  refine accept mean11_113_a3 ?_
  refine accept mean11_113_a2 ?_
  refine accept mean11_113_b4 ?_
  refine accept mean11_113_b3 ?_
  refine accept mean11_113_b2 ?_
  simp

private theorem mean11_114_a4 : check data11 dataPacked11 114 (Count.a4 114) = true := numeric_to_check (Count.a4 114) Numeric.ok_11_114_a4 (by decide +kernel) (by rfl)
private theorem mean11_114_a3 : check data11 dataPacked11 114 (Count.a3 114) = true := numeric_to_check (Count.a3 114) Numeric.ok_11_114_a3 (by decide +kernel) (by rfl)
private theorem mean11_114_a2 : check data11 dataPacked11 114 (Count.a2 114) = true := numeric_to_check (Count.a2 114) Numeric.ok_11_114_a2 (by decide +kernel) (by rfl)
private theorem mean11_114_b4 : check data11 dataPacked11 114 (Count.b4 114) = true := numeric_to_check (Count.b4 114) Numeric.ok_11_114_b4 (by decide +kernel) (by rfl)
private theorem mean11_114_b3 : check data11 dataPacked11 114 (Count.b3 114) = true := numeric_to_check (Count.b3 114) Numeric.ok_11_114_b3 (by decide +kernel) (by rfl)
private theorem mean11_114_b2 : check data11 dataPacked11 114 (Count.b2 114) = true := numeric_to_check (Count.b2 114) Numeric.ok_11_114_b2 (by decide +kernel) (by rfl)

private theorem mean11_114 : core data11 dataPacked11 114 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_114_a4 ?_
  refine accept mean11_114_a3 ?_
  refine accept mean11_114_a2 ?_
  refine accept mean11_114_b4 ?_
  refine accept mean11_114_b3 ?_
  refine accept mean11_114_b2 ?_
  simp

private theorem mean11_115_a4 : check data11 dataPacked11 115 (Count.a4 115) = true := numeric_to_check (Count.a4 115) Numeric.ok_11_115_a4 (by decide +kernel) (by rfl)
private theorem mean11_115_a3 : check data11 dataPacked11 115 (Count.a3 115) = true := numeric_to_check (Count.a3 115) Numeric.ok_11_115_a3 (by decide +kernel) (by rfl)
private theorem mean11_115_a2 : check data11 dataPacked11 115 (Count.a2 115) = true := numeric_to_check (Count.a2 115) Numeric.ok_11_115_a2 (by decide +kernel) (by rfl)
private theorem mean11_115_b4 : check data11 dataPacked11 115 (Count.b4 115) = true := numeric_to_check (Count.b4 115) Numeric.ok_11_115_b4 (by decide +kernel) (by rfl)
private theorem mean11_115_b3 : check data11 dataPacked11 115 (Count.b3 115) = true := numeric_to_check (Count.b3 115) Numeric.ok_11_115_b3 (by decide +kernel) (by rfl)
private theorem mean11_115_b2 : check data11 dataPacked11 115 (Count.b2 115) = true := numeric_to_check (Count.b2 115) Numeric.ok_11_115_b2 (by decide +kernel) (by rfl)

private theorem mean11_115 : core data11 dataPacked11 115 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_115_a4 ?_
  refine accept mean11_115_a3 ?_
  refine accept mean11_115_a2 ?_
  refine accept mean11_115_b4 ?_
  refine accept mean11_115_b3 ?_
  refine accept mean11_115_b2 ?_
  simp

private theorem mean11_116_a4 : check data11 dataPacked11 116 (Count.a4 116) = true := numeric_to_check (Count.a4 116) Numeric.ok_11_116_a4 (by decide +kernel) (by rfl)
private theorem mean11_116_a3 : check data11 dataPacked11 116 (Count.a3 116) = true := numeric_to_check (Count.a3 116) Numeric.ok_11_116_a3 (by decide +kernel) (by rfl)
private theorem mean11_116_a2 : check data11 dataPacked11 116 (Count.a2 116) = true := numeric_to_check (Count.a2 116) Numeric.ok_11_116_a2 (by decide +kernel) (by rfl)
private theorem mean11_116_b4 : check data11 dataPacked11 116 (Count.b4 116) = true := numeric_to_check (Count.b4 116) Numeric.ok_11_116_b4 (by decide +kernel) (by rfl)
private theorem mean11_116_b3 : check data11 dataPacked11 116 (Count.b3 116) = true := numeric_to_check (Count.b3 116) Numeric.ok_11_116_b3 (by decide +kernel) (by rfl)
private theorem mean11_116_b2 : check data11 dataPacked11 116 (Count.b2 116) = true := numeric_to_check (Count.b2 116) Numeric.ok_11_116_b2 (by decide +kernel) (by rfl)

private theorem mean11_116 : core data11 dataPacked11 116 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_116_a4 ?_
  refine accept mean11_116_a3 ?_
  refine accept mean11_116_a2 ?_
  refine accept mean11_116_b4 ?_
  refine accept mean11_116_b3 ?_
  refine accept mean11_116_b2 ?_
  simp

private theorem mean11_117_a4 : check data11 dataPacked11 117 (Count.a4 117) = true := numeric_to_check (Count.a4 117) Numeric.ok_11_117_a4 (by decide +kernel) (by rfl)
private theorem mean11_117_a3 : check data11 dataPacked11 117 (Count.a3 117) = true := numeric_to_check (Count.a3 117) Numeric.ok_11_117_a3 (by decide +kernel) (by rfl)
private theorem mean11_117_a2 : check data11 dataPacked11 117 (Count.a2 117) = true := numeric_to_check (Count.a2 117) Numeric.ok_11_117_a2 (by decide +kernel) (by rfl)
private theorem mean11_117_b4 : check data11 dataPacked11 117 (Count.b4 117) = true := numeric_to_check (Count.b4 117) Numeric.ok_11_117_b4 (by decide +kernel) (by rfl)
private theorem mean11_117_b3 : check data11 dataPacked11 117 (Count.b3 117) = true := numeric_to_check (Count.b3 117) Numeric.ok_11_117_b3 (by decide +kernel) (by rfl)
private theorem mean11_117_b2 : check data11 dataPacked11 117 (Count.b2 117) = true := numeric_to_check (Count.b2 117) Numeric.ok_11_117_b2 (by decide +kernel) (by rfl)

private theorem mean11_117 : core data11 dataPacked11 117 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_117_a4 ?_
  refine accept mean11_117_a3 ?_
  refine accept mean11_117_a2 ?_
  refine accept mean11_117_b4 ?_
  refine accept mean11_117_b3 ?_
  refine accept mean11_117_b2 ?_
  simp

private theorem mean11_118_a4 : check data11 dataPacked11 118 (Count.a4 118) = true := numeric_to_check (Count.a4 118) Numeric.ok_11_118_a4 (by decide +kernel) (by rfl)
private theorem mean11_118_a3 : check data11 dataPacked11 118 (Count.a3 118) = true := numeric_to_check (Count.a3 118) Numeric.ok_11_118_a3 (by decide +kernel) (by rfl)
private theorem mean11_118_a2 : check data11 dataPacked11 118 (Count.a2 118) = true := numeric_to_check (Count.a2 118) Numeric.ok_11_118_a2 (by decide +kernel) (by rfl)
private theorem mean11_118_b4 : check data11 dataPacked11 118 (Count.b4 118) = true := numeric_to_check (Count.b4 118) Numeric.ok_11_118_b4 (by decide +kernel) (by rfl)
private theorem mean11_118_b3 : check data11 dataPacked11 118 (Count.b3 118) = true := numeric_to_check (Count.b3 118) Numeric.ok_11_118_b3 (by decide +kernel) (by rfl)
private theorem mean11_118_b2 : check data11 dataPacked11 118 (Count.b2 118) = true := numeric_to_check (Count.b2 118) Numeric.ok_11_118_b2 (by decide +kernel) (by rfl)

private theorem mean11_118 : core data11 dataPacked11 118 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_118_a4 ?_
  refine accept mean11_118_a3 ?_
  refine accept mean11_118_a2 ?_
  refine accept mean11_118_b4 ?_
  refine accept mean11_118_b3 ?_
  refine accept mean11_118_b2 ?_
  simp

private theorem mean11_119_a4 : check data11 dataPacked11 119 (Count.a4 119) = true := numeric_to_check (Count.a4 119) Numeric.ok_11_119_a4 (by decide +kernel) (by rfl)
private theorem mean11_119_a3 : check data11 dataPacked11 119 (Count.a3 119) = true := numeric_to_check (Count.a3 119) Numeric.ok_11_119_a3 (by decide +kernel) (by rfl)
private theorem mean11_119_a2 : check data11 dataPacked11 119 (Count.a2 119) = true := numeric_to_check (Count.a2 119) Numeric.ok_11_119_a2 (by decide +kernel) (by rfl)
private theorem mean11_119_b4 : check data11 dataPacked11 119 (Count.b4 119) = true := numeric_to_check (Count.b4 119) Numeric.ok_11_119_b4 (by decide +kernel) (by rfl)
private theorem mean11_119_b3 : check data11 dataPacked11 119 (Count.b3 119) = true := numeric_to_check (Count.b3 119) Numeric.ok_11_119_b3 (by decide +kernel) (by rfl)
private theorem mean11_119_b2 : check data11 dataPacked11 119 (Count.b2 119) = true := numeric_to_check (Count.b2 119) Numeric.ok_11_119_b2 (by decide +kernel) (by rfl)

private theorem mean11_119 : core data11 dataPacked11 119 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_119_a4 ?_
  refine accept mean11_119_a3 ?_
  refine accept mean11_119_a2 ?_
  refine accept mean11_119_b4 ?_
  refine accept mean11_119_b3 ?_
  refine accept mean11_119_b2 ?_
  simp

theorem spanE11V112 : Segment data11 dataPacked11 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean11_112)
  (single mean11_113))
  (join 114 1 1
  (single mean11_114)
  (single mean11_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean11_116)
  (single mean11_117))
  (join 118 1 1
  (single mean11_118)
  (single mean11_119))))


private theorem mean11_120_a4 : check data11 dataPacked11 120 (Count.a4 120) = true := numeric_to_check (Count.a4 120) Numeric.ok_11_120_a4 (by decide +kernel) (by rfl)
private theorem mean11_120_a3 : check data11 dataPacked11 120 (Count.a3 120) = true := numeric_to_check (Count.a3 120) Numeric.ok_11_120_a3 (by decide +kernel) (by rfl)
private theorem mean11_120_a2 : check data11 dataPacked11 120 (Count.a2 120) = true := numeric_to_check (Count.a2 120) Numeric.ok_11_120_a2 (by decide +kernel) (by rfl)
private theorem mean11_120_b4 : check data11 dataPacked11 120 (Count.b4 120) = true := numeric_to_check (Count.b4 120) Numeric.ok_11_120_b4 (by decide +kernel) (by rfl)
private theorem mean11_120_b3 : check data11 dataPacked11 120 (Count.b3 120) = true := numeric_to_check (Count.b3 120) Numeric.ok_11_120_b3 (by decide +kernel) (by rfl)
private theorem mean11_120_b2 : check data11 dataPacked11 120 (Count.b2 120) = true := numeric_to_check (Count.b2 120) Numeric.ok_11_120_b2 (by decide +kernel) (by rfl)

private theorem mean11_120 : core data11 dataPacked11 120 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_120_a4 ?_
  refine accept mean11_120_a3 ?_
  refine accept mean11_120_a2 ?_
  refine accept mean11_120_b4 ?_
  refine accept mean11_120_b3 ?_
  refine accept mean11_120_b2 ?_
  simp

private theorem mean11_121_a4 : check data11 dataPacked11 121 (Count.a4 121) = true := numeric_to_check (Count.a4 121) Numeric.ok_11_121_a4 (by decide +kernel) (by rfl)
private theorem mean11_121_a3 : check data11 dataPacked11 121 (Count.a3 121) = true := numeric_to_check (Count.a3 121) Numeric.ok_11_121_a3 (by decide +kernel) (by rfl)
private theorem mean11_121_a2 : check data11 dataPacked11 121 (Count.a2 121) = true := numeric_to_check (Count.a2 121) Numeric.ok_11_121_a2 (by decide +kernel) (by rfl)
private theorem mean11_121_b4 : check data11 dataPacked11 121 (Count.b4 121) = true := numeric_to_check (Count.b4 121) Numeric.ok_11_121_b4 (by decide +kernel) (by rfl)
private theorem mean11_121_b3 : check data11 dataPacked11 121 (Count.b3 121) = true := numeric_to_check (Count.b3 121) Numeric.ok_11_121_b3 (by decide +kernel) (by rfl)
private theorem mean11_121_b2 : check data11 dataPacked11 121 (Count.b2 121) = true := numeric_to_check (Count.b2 121) Numeric.ok_11_121_b2 (by decide +kernel) (by rfl)

private theorem mean11_121 : core data11 dataPacked11 121 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_121_a4 ?_
  refine accept mean11_121_a3 ?_
  refine accept mean11_121_a2 ?_
  refine accept mean11_121_b4 ?_
  refine accept mean11_121_b3 ?_
  refine accept mean11_121_b2 ?_
  simp

private theorem mean11_122_a4 : check data11 dataPacked11 122 (Count.a4 122) = true := numeric_to_check (Count.a4 122) Numeric.ok_11_122_a4 (by decide +kernel) (by rfl)
private theorem mean11_122_a3 : check data11 dataPacked11 122 (Count.a3 122) = true := numeric_to_check (Count.a3 122) Numeric.ok_11_122_a3 (by decide +kernel) (by rfl)
private theorem mean11_122_a2 : check data11 dataPacked11 122 (Count.a2 122) = true := numeric_to_check (Count.a2 122) Numeric.ok_11_122_a2 (by decide +kernel) (by rfl)
private theorem mean11_122_b4 : check data11 dataPacked11 122 (Count.b4 122) = true := numeric_to_check (Count.b4 122) Numeric.ok_11_122_b4 (by decide +kernel) (by rfl)
private theorem mean11_122_b3 : check data11 dataPacked11 122 (Count.b3 122) = true := numeric_to_check (Count.b3 122) Numeric.ok_11_122_b3 (by decide +kernel) (by rfl)
private theorem mean11_122_b2 : check data11 dataPacked11 122 (Count.b2 122) = true := numeric_to_check (Count.b2 122) Numeric.ok_11_122_b2 (by decide +kernel) (by rfl)

private theorem mean11_122 : core data11 dataPacked11 122 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_122_a4 ?_
  refine accept mean11_122_a3 ?_
  refine accept mean11_122_a2 ?_
  refine accept mean11_122_b4 ?_
  refine accept mean11_122_b3 ?_
  refine accept mean11_122_b2 ?_
  simp

private theorem mean11_123_a4 : check data11 dataPacked11 123 (Count.a4 123) = true := numeric_to_check (Count.a4 123) Numeric.ok_11_123_a4 (by decide +kernel) (by rfl)
private theorem mean11_123_a3 : check data11 dataPacked11 123 (Count.a3 123) = true := numeric_to_check (Count.a3 123) Numeric.ok_11_123_a3 (by decide +kernel) (by rfl)
private theorem mean11_123_a2 : check data11 dataPacked11 123 (Count.a2 123) = true := numeric_to_check (Count.a2 123) Numeric.ok_11_123_a2 (by decide +kernel) (by rfl)
private theorem mean11_123_b4 : check data11 dataPacked11 123 (Count.b4 123) = true := numeric_to_check (Count.b4 123) Numeric.ok_11_123_b4 (by decide +kernel) (by rfl)
private theorem mean11_123_b3 : check data11 dataPacked11 123 (Count.b3 123) = true := numeric_to_check (Count.b3 123) Numeric.ok_11_123_b3 (by decide +kernel) (by rfl)
private theorem mean11_123_b2 : check data11 dataPacked11 123 (Count.b2 123) = true := numeric_to_check (Count.b2 123) Numeric.ok_11_123_b2 (by decide +kernel) (by rfl)

private theorem mean11_123 : core data11 dataPacked11 123 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_123_a4 ?_
  refine accept mean11_123_a3 ?_
  refine accept mean11_123_a2 ?_
  refine accept mean11_123_b4 ?_
  refine accept mean11_123_b3 ?_
  refine accept mean11_123_b2 ?_
  simp

private theorem mean11_124_a4 : check data11 dataPacked11 124 (Count.a4 124) = true := numeric_to_check (Count.a4 124) Numeric.ok_11_124_a4 (by decide +kernel) (by rfl)
private theorem mean11_124_a3 : check data11 dataPacked11 124 (Count.a3 124) = true := numeric_to_check (Count.a3 124) Numeric.ok_11_124_a3 (by decide +kernel) (by rfl)
private theorem mean11_124_a2 : check data11 dataPacked11 124 (Count.a2 124) = true := numeric_to_check (Count.a2 124) Numeric.ok_11_124_a2 (by decide +kernel) (by rfl)
private theorem mean11_124_b4 : check data11 dataPacked11 124 (Count.b4 124) = true := numeric_to_check (Count.b4 124) Numeric.ok_11_124_b4 (by decide +kernel) (by rfl)
private theorem mean11_124_b3 : check data11 dataPacked11 124 (Count.b3 124) = true := numeric_to_check (Count.b3 124) Numeric.ok_11_124_b3 (by decide +kernel) (by rfl)
private theorem mean11_124_b2 : check data11 dataPacked11 124 (Count.b2 124) = true := numeric_to_check (Count.b2 124) Numeric.ok_11_124_b2 (by decide +kernel) (by rfl)

private theorem mean11_124 : core data11 dataPacked11 124 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_124_a4 ?_
  refine accept mean11_124_a3 ?_
  refine accept mean11_124_a2 ?_
  refine accept mean11_124_b4 ?_
  refine accept mean11_124_b3 ?_
  refine accept mean11_124_b2 ?_
  simp

private theorem mean11_125_a4 : check data11 dataPacked11 125 (Count.a4 125) = true := numeric_to_check (Count.a4 125) Numeric.ok_11_125_a4 (by decide +kernel) (by rfl)
private theorem mean11_125_a3 : check data11 dataPacked11 125 (Count.a3 125) = true := numeric_to_check (Count.a3 125) Numeric.ok_11_125_a3 (by decide +kernel) (by rfl)
private theorem mean11_125_a2 : check data11 dataPacked11 125 (Count.a2 125) = true := numeric_to_check (Count.a2 125) Numeric.ok_11_125_a2 (by decide +kernel) (by rfl)
private theorem mean11_125_b4 : check data11 dataPacked11 125 (Count.b4 125) = true := numeric_to_check (Count.b4 125) Numeric.ok_11_125_b4 (by decide +kernel) (by rfl)
private theorem mean11_125_b3 : check data11 dataPacked11 125 (Count.b3 125) = true := numeric_to_check (Count.b3 125) Numeric.ok_11_125_b3 (by decide +kernel) (by rfl)
private theorem mean11_125_b2 : check data11 dataPacked11 125 (Count.b2 125) = true := numeric_to_check (Count.b2 125) Numeric.ok_11_125_b2 (by decide +kernel) (by rfl)

private theorem mean11_125 : core data11 dataPacked11 125 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_125_a4 ?_
  refine accept mean11_125_a3 ?_
  refine accept mean11_125_a2 ?_
  refine accept mean11_125_b4 ?_
  refine accept mean11_125_b3 ?_
  refine accept mean11_125_b2 ?_
  simp

private theorem mean11_126_a4 : check data11 dataPacked11 126 (Count.a4 126) = true := numeric_to_check (Count.a4 126) Numeric.ok_11_126_a4 (by decide +kernel) (by rfl)
private theorem mean11_126_a3 : check data11 dataPacked11 126 (Count.a3 126) = true := numeric_to_check (Count.a3 126) Numeric.ok_11_126_a3 (by decide +kernel) (by rfl)
private theorem mean11_126_a2 : check data11 dataPacked11 126 (Count.a2 126) = true := numeric_to_check (Count.a2 126) Numeric.ok_11_126_a2 (by decide +kernel) (by rfl)
private theorem mean11_126_b4 : check data11 dataPacked11 126 (Count.b4 126) = true := numeric_to_check (Count.b4 126) Numeric.ok_11_126_b4 (by decide +kernel) (by rfl)
private theorem mean11_126_b3 : check data11 dataPacked11 126 (Count.b3 126) = true := numeric_to_check (Count.b3 126) Numeric.ok_11_126_b3 (by decide +kernel) (by rfl)
private theorem mean11_126_b2 : check data11 dataPacked11 126 (Count.b2 126) = true := numeric_to_check (Count.b2 126) Numeric.ok_11_126_b2 (by decide +kernel) (by rfl)

private theorem mean11_126 : core data11 dataPacked11 126 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_126_a4 ?_
  refine accept mean11_126_a3 ?_
  refine accept mean11_126_a2 ?_
  refine accept mean11_126_b4 ?_
  refine accept mean11_126_b3 ?_
  refine accept mean11_126_b2 ?_
  simp

private theorem mean11_127_a4 : check data11 dataPacked11 127 (Count.a4 127) = true := numeric_to_check (Count.a4 127) Numeric.ok_11_127_a4 (by decide +kernel) (by rfl)
private theorem mean11_127_a3 : check data11 dataPacked11 127 (Count.a3 127) = true := numeric_to_check (Count.a3 127) Numeric.ok_11_127_a3 (by decide +kernel) (by rfl)
private theorem mean11_127_a2 : check data11 dataPacked11 127 (Count.a2 127) = true := numeric_to_check (Count.a2 127) Numeric.ok_11_127_a2 (by decide +kernel) (by rfl)
private theorem mean11_127_b4 : check data11 dataPacked11 127 (Count.b4 127) = true := numeric_to_check (Count.b4 127) Numeric.ok_11_127_b4 (by decide +kernel) (by rfl)
private theorem mean11_127_b3 : check data11 dataPacked11 127 (Count.b3 127) = true := numeric_to_check (Count.b3 127) Numeric.ok_11_127_b3 (by decide +kernel) (by rfl)
private theorem mean11_127_b2 : check data11 dataPacked11 127 (Count.b2 127) = true := numeric_to_check (Count.b2 127) Numeric.ok_11_127_b2 (by decide +kernel) (by rfl)

private theorem mean11_127 : core data11 dataPacked11 127 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_127_a4 ?_
  refine accept mean11_127_a3 ?_
  refine accept mean11_127_a2 ?_
  refine accept mean11_127_b4 ?_
  refine accept mean11_127_b3 ?_
  refine accept mean11_127_b2 ?_
  simp

theorem spanE11V120 : Segment data11 dataPacked11 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean11_120)
  (single mean11_121))
  (join 122 1 1
  (single mean11_122)
  (single mean11_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean11_124)
  (single mean11_125))
  (join 126 1 1
  (single mean11_126)
  (single mean11_127))))


private theorem mean11_128_a4 : check data11 dataPacked11 128 (Count.a4 128) = true := numeric_to_check (Count.a4 128) Numeric.ok_11_128_a4 (by decide +kernel) (by rfl)
private theorem mean11_128_a3 : check data11 dataPacked11 128 (Count.a3 128) = true := numeric_to_check (Count.a3 128) Numeric.ok_11_128_a3 (by decide +kernel) (by rfl)
private theorem mean11_128_a2 : check data11 dataPacked11 128 (Count.a2 128) = true := numeric_to_check (Count.a2 128) Numeric.ok_11_128_a2 (by decide +kernel) (by rfl)
private theorem mean11_128_b4 : check data11 dataPacked11 128 (Count.b4 128) = true := numeric_to_check (Count.b4 128) Numeric.ok_11_128_b4 (by decide +kernel) (by rfl)
private theorem mean11_128_b3 : check data11 dataPacked11 128 (Count.b3 128) = true := numeric_to_check (Count.b3 128) Numeric.ok_11_128_b3 (by decide +kernel) (by rfl)
private theorem mean11_128_b2 : check data11 dataPacked11 128 (Count.b2 128) = true := numeric_to_check (Count.b2 128) Numeric.ok_11_128_b2 (by decide +kernel) (by rfl)

private theorem mean11_128 : core data11 dataPacked11 128 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_128_a4 ?_
  refine accept mean11_128_a3 ?_
  refine accept mean11_128_a2 ?_
  refine accept mean11_128_b4 ?_
  refine accept mean11_128_b3 ?_
  refine accept mean11_128_b2 ?_
  simp

private theorem mean11_129_a4 : check data11 dataPacked11 129 (Count.a4 129) = true := numeric_to_check (Count.a4 129) Numeric.ok_11_129_a4 (by decide +kernel) (by rfl)
private theorem mean11_129_a3 : check data11 dataPacked11 129 (Count.a3 129) = true := numeric_to_check (Count.a3 129) Numeric.ok_11_129_a3 (by decide +kernel) (by rfl)
private theorem mean11_129_a2 : check data11 dataPacked11 129 (Count.a2 129) = true := numeric_to_check (Count.a2 129) Numeric.ok_11_129_a2 (by decide +kernel) (by rfl)
private theorem mean11_129_b4 : check data11 dataPacked11 129 (Count.b4 129) = true := numeric_to_check (Count.b4 129) Numeric.ok_11_129_b4 (by decide +kernel) (by rfl)
private theorem mean11_129_b3 : check data11 dataPacked11 129 (Count.b3 129) = true := numeric_to_check (Count.b3 129) Numeric.ok_11_129_b3 (by decide +kernel) (by rfl)
private theorem mean11_129_b2 : check data11 dataPacked11 129 (Count.b2 129) = true := numeric_to_check (Count.b2 129) Numeric.ok_11_129_b2 (by decide +kernel) (by rfl)

private theorem mean11_129 : core data11 dataPacked11 129 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_129_a4 ?_
  refine accept mean11_129_a3 ?_
  refine accept mean11_129_a2 ?_
  refine accept mean11_129_b4 ?_
  refine accept mean11_129_b3 ?_
  refine accept mean11_129_b2 ?_
  simp

private theorem mean11_130_a4 : check data11 dataPacked11 130 (Count.a4 130) = true := numeric_to_check (Count.a4 130) Numeric.ok_11_130_a4 (by decide +kernel) (by rfl)
private theorem mean11_130_a3 : check data11 dataPacked11 130 (Count.a3 130) = true := numeric_to_check (Count.a3 130) Numeric.ok_11_130_a3 (by decide +kernel) (by rfl)
private theorem mean11_130_a2 : check data11 dataPacked11 130 (Count.a2 130) = true := numeric_to_check (Count.a2 130) Numeric.ok_11_130_a2 (by decide +kernel) (by rfl)
private theorem mean11_130_b4 : check data11 dataPacked11 130 (Count.b4 130) = true := numeric_to_check (Count.b4 130) Numeric.ok_11_130_b4 (by decide +kernel) (by rfl)
private theorem mean11_130_b3 : check data11 dataPacked11 130 (Count.b3 130) = true := numeric_to_check (Count.b3 130) Numeric.ok_11_130_b3 (by decide +kernel) (by rfl)
private theorem mean11_130_b2 : check data11 dataPacked11 130 (Count.b2 130) = true := numeric_to_check (Count.b2 130) Numeric.ok_11_130_b2 (by decide +kernel) (by rfl)

private theorem mean11_130 : core data11 dataPacked11 130 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_130_a4 ?_
  refine accept mean11_130_a3 ?_
  refine accept mean11_130_a2 ?_
  refine accept mean11_130_b4 ?_
  refine accept mean11_130_b3 ?_
  refine accept mean11_130_b2 ?_
  simp

private theorem mean11_131_a4 : check data11 dataPacked11 131 (Count.a4 131) = true := numeric_to_check (Count.a4 131) Numeric.ok_11_131_a4 (by decide +kernel) (by rfl)
private theorem mean11_131_a3 : check data11 dataPacked11 131 (Count.a3 131) = true := numeric_to_check (Count.a3 131) Numeric.ok_11_131_a3 (by decide +kernel) (by rfl)
private theorem mean11_131_a2 : check data11 dataPacked11 131 (Count.a2 131) = true := numeric_to_check (Count.a2 131) Numeric.ok_11_131_a2 (by decide +kernel) (by rfl)
private theorem mean11_131_b4 : check data11 dataPacked11 131 (Count.b4 131) = true := numeric_to_check (Count.b4 131) Numeric.ok_11_131_b4 (by decide +kernel) (by rfl)
private theorem mean11_131_b3 : check data11 dataPacked11 131 (Count.b3 131) = true := numeric_to_check (Count.b3 131) Numeric.ok_11_131_b3 (by decide +kernel) (by rfl)
private theorem mean11_131_b2 : check data11 dataPacked11 131 (Count.b2 131) = true := numeric_to_check (Count.b2 131) Numeric.ok_11_131_b2 (by decide +kernel) (by rfl)

private theorem mean11_131 : core data11 dataPacked11 131 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_131_a4 ?_
  refine accept mean11_131_a3 ?_
  refine accept mean11_131_a2 ?_
  refine accept mean11_131_b4 ?_
  refine accept mean11_131_b3 ?_
  refine accept mean11_131_b2 ?_
  simp

private theorem mean11_132_a4 : check data11 dataPacked11 132 (Count.a4 132) = true := numeric_to_check (Count.a4 132) Numeric.ok_11_132_a4 (by decide +kernel) (by rfl)
private theorem mean11_132_a3 : check data11 dataPacked11 132 (Count.a3 132) = true := numeric_to_check (Count.a3 132) Numeric.ok_11_132_a3 (by decide +kernel) (by rfl)
private theorem mean11_132_a2 : check data11 dataPacked11 132 (Count.a2 132) = true := numeric_to_check (Count.a2 132) Numeric.ok_11_132_a2 (by decide +kernel) (by rfl)
private theorem mean11_132_b4 : check data11 dataPacked11 132 (Count.b4 132) = true := numeric_to_check (Count.b4 132) Numeric.ok_11_132_b4 (by decide +kernel) (by rfl)
private theorem mean11_132_b3 : check data11 dataPacked11 132 (Count.b3 132) = true := numeric_to_check (Count.b3 132) Numeric.ok_11_132_b3 (by decide +kernel) (by rfl)
private theorem mean11_132_b2 : check data11 dataPacked11 132 (Count.b2 132) = true := numeric_to_check (Count.b2 132) Numeric.ok_11_132_b2 (by decide +kernel) (by rfl)

private theorem mean11_132 : core data11 dataPacked11 132 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_132_a4 ?_
  refine accept mean11_132_a3 ?_
  refine accept mean11_132_a2 ?_
  refine accept mean11_132_b4 ?_
  refine accept mean11_132_b3 ?_
  refine accept mean11_132_b2 ?_
  simp

private theorem mean11_133_a4 : check data11 dataPacked11 133 (Count.a4 133) = true := numeric_to_check (Count.a4 133) Numeric.ok_11_133_a4 (by decide +kernel) (by rfl)
private theorem mean11_133_a3 : check data11 dataPacked11 133 (Count.a3 133) = true := numeric_to_check (Count.a3 133) Numeric.ok_11_133_a3 (by decide +kernel) (by rfl)
private theorem mean11_133_a2 : check data11 dataPacked11 133 (Count.a2 133) = true := numeric_to_check (Count.a2 133) Numeric.ok_11_133_a2 (by decide +kernel) (by rfl)
private theorem mean11_133_b4 : check data11 dataPacked11 133 (Count.b4 133) = true := numeric_to_check (Count.b4 133) Numeric.ok_11_133_b4 (by decide +kernel) (by rfl)
private theorem mean11_133_b3 : check data11 dataPacked11 133 (Count.b3 133) = true := numeric_to_check (Count.b3 133) Numeric.ok_11_133_b3 (by decide +kernel) (by rfl)
private theorem mean11_133_b2 : check data11 dataPacked11 133 (Count.b2 133) = true := numeric_to_check (Count.b2 133) Numeric.ok_11_133_b2 (by decide +kernel) (by rfl)

private theorem mean11_133 : core data11 dataPacked11 133 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_133_a4 ?_
  refine accept mean11_133_a3 ?_
  refine accept mean11_133_a2 ?_
  refine accept mean11_133_b4 ?_
  refine accept mean11_133_b3 ?_
  refine accept mean11_133_b2 ?_
  simp

private theorem mean11_134_a4 : check data11 dataPacked11 134 (Count.a4 134) = true := numeric_to_check (Count.a4 134) Numeric.ok_11_134_a4 (by decide +kernel) (by rfl)
private theorem mean11_134_a3 : check data11 dataPacked11 134 (Count.a3 134) = true := numeric_to_check (Count.a3 134) Numeric.ok_11_134_a3 (by decide +kernel) (by rfl)
private theorem mean11_134_a2 : check data11 dataPacked11 134 (Count.a2 134) = true := numeric_to_check (Count.a2 134) Numeric.ok_11_134_a2 (by decide +kernel) (by rfl)
private theorem mean11_134_b4 : check data11 dataPacked11 134 (Count.b4 134) = true := numeric_to_check (Count.b4 134) Numeric.ok_11_134_b4 (by decide +kernel) (by rfl)
private theorem mean11_134_b3 : check data11 dataPacked11 134 (Count.b3 134) = true := numeric_to_check (Count.b3 134) Numeric.ok_11_134_b3 (by decide +kernel) (by rfl)
private theorem mean11_134_b2 : check data11 dataPacked11 134 (Count.b2 134) = true := numeric_to_check (Count.b2 134) Numeric.ok_11_134_b2 (by decide +kernel) (by rfl)

private theorem mean11_134 : core data11 dataPacked11 134 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_134_a4 ?_
  refine accept mean11_134_a3 ?_
  refine accept mean11_134_a2 ?_
  refine accept mean11_134_b4 ?_
  refine accept mean11_134_b3 ?_
  refine accept mean11_134_b2 ?_
  simp

private theorem mean11_135_a4 : check data11 dataPacked11 135 (Count.a4 135) = true := numeric_to_check (Count.a4 135) Numeric.ok_11_135_a4 (by decide +kernel) (by rfl)
private theorem mean11_135_a3 : check data11 dataPacked11 135 (Count.a3 135) = true := numeric_to_check (Count.a3 135) Numeric.ok_11_135_a3 (by decide +kernel) (by rfl)
private theorem mean11_135_a2 : check data11 dataPacked11 135 (Count.a2 135) = true := numeric_to_check (Count.a2 135) Numeric.ok_11_135_a2 (by decide +kernel) (by rfl)
private theorem mean11_135_b4 : check data11 dataPacked11 135 (Count.b4 135) = true := numeric_to_check (Count.b4 135) Numeric.ok_11_135_b4 (by decide +kernel) (by rfl)
private theorem mean11_135_b3 : check data11 dataPacked11 135 (Count.b3 135) = true := numeric_to_check (Count.b3 135) Numeric.ok_11_135_b3 (by decide +kernel) (by rfl)
private theorem mean11_135_b2 : check data11 dataPacked11 135 (Count.b2 135) = true := numeric_to_check (Count.b2 135) Numeric.ok_11_135_b2 (by decide +kernel) (by rfl)

private theorem mean11_135 : core data11 dataPacked11 135 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_135_a4 ?_
  refine accept mean11_135_a3 ?_
  refine accept mean11_135_a2 ?_
  refine accept mean11_135_b4 ?_
  refine accept mean11_135_b3 ?_
  refine accept mean11_135_b2 ?_
  simp

theorem spanE11V128 : Segment data11 dataPacked11 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean11_128)
  (single mean11_129))
  (join 130 1 1
  (single mean11_130)
  (single mean11_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean11_132)
  (single mean11_133))
  (join 134 1 1
  (single mean11_134)
  (single mean11_135))))


private theorem mean11_136_a4 : check data11 dataPacked11 136 (Count.a4 136) = true := numeric_to_check (Count.a4 136) Numeric.ok_11_136_a4 (by decide +kernel) (by rfl)
private theorem mean11_136_a3 : check data11 dataPacked11 136 (Count.a3 136) = true := numeric_to_check (Count.a3 136) Numeric.ok_11_136_a3 (by decide +kernel) (by rfl)
private theorem mean11_136_a2 : check data11 dataPacked11 136 (Count.a2 136) = true := numeric_to_check (Count.a2 136) Numeric.ok_11_136_a2 (by decide +kernel) (by rfl)
private theorem mean11_136_b4 : check data11 dataPacked11 136 (Count.b4 136) = true := numeric_to_check (Count.b4 136) Numeric.ok_11_136_b4 (by decide +kernel) (by rfl)
private theorem mean11_136_b3 : check data11 dataPacked11 136 (Count.b3 136) = true := numeric_to_check (Count.b3 136) Numeric.ok_11_136_b3 (by decide +kernel) (by rfl)
private theorem mean11_136_b2 : check data11 dataPacked11 136 (Count.b2 136) = true := numeric_to_check (Count.b2 136) Numeric.ok_11_136_b2 (by decide +kernel) (by rfl)

private theorem mean11_136 : core data11 dataPacked11 136 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_136_a4 ?_
  refine accept mean11_136_a3 ?_
  refine accept mean11_136_a2 ?_
  refine accept mean11_136_b4 ?_
  refine accept mean11_136_b3 ?_
  refine accept mean11_136_b2 ?_
  simp

private theorem mean11_137_a4 : check data11 dataPacked11 137 (Count.a4 137) = true := numeric_to_check (Count.a4 137) Numeric.ok_11_137_a4 (by decide +kernel) (by rfl)
private theorem mean11_137_a3 : check data11 dataPacked11 137 (Count.a3 137) = true := numeric_to_check (Count.a3 137) Numeric.ok_11_137_a3 (by decide +kernel) (by rfl)
private theorem mean11_137_a2 : check data11 dataPacked11 137 (Count.a2 137) = true := numeric_to_check (Count.a2 137) Numeric.ok_11_137_a2 (by decide +kernel) (by rfl)
private theorem mean11_137_b4 : check data11 dataPacked11 137 (Count.b4 137) = true := numeric_to_check (Count.b4 137) Numeric.ok_11_137_b4 (by decide +kernel) (by rfl)
private theorem mean11_137_b3 : check data11 dataPacked11 137 (Count.b3 137) = true := numeric_to_check (Count.b3 137) Numeric.ok_11_137_b3 (by decide +kernel) (by rfl)
private theorem mean11_137_b2 : check data11 dataPacked11 137 (Count.b2 137) = true := numeric_to_check (Count.b2 137) Numeric.ok_11_137_b2 (by decide +kernel) (by rfl)

private theorem mean11_137 : core data11 dataPacked11 137 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_137_a4 ?_
  refine accept mean11_137_a3 ?_
  refine accept mean11_137_a2 ?_
  refine accept mean11_137_b4 ?_
  refine accept mean11_137_b3 ?_
  refine accept mean11_137_b2 ?_
  simp

private theorem mean11_138_a4 : check data11 dataPacked11 138 (Count.a4 138) = true := numeric_to_check (Count.a4 138) Numeric.ok_11_138_a4 (by decide +kernel) (by rfl)
private theorem mean11_138_a3 : check data11 dataPacked11 138 (Count.a3 138) = true := numeric_to_check (Count.a3 138) Numeric.ok_11_138_a3 (by decide +kernel) (by rfl)
private theorem mean11_138_a2 : check data11 dataPacked11 138 (Count.a2 138) = true := numeric_to_check (Count.a2 138) Numeric.ok_11_138_a2 (by decide +kernel) (by rfl)
private theorem mean11_138_b4 : check data11 dataPacked11 138 (Count.b4 138) = true := numeric_to_check (Count.b4 138) Numeric.ok_11_138_b4 (by decide +kernel) (by rfl)
private theorem mean11_138_b3 : check data11 dataPacked11 138 (Count.b3 138) = true := numeric_to_check (Count.b3 138) Numeric.ok_11_138_b3 (by decide +kernel) (by rfl)
private theorem mean11_138_b2 : check data11 dataPacked11 138 (Count.b2 138) = true := numeric_to_check (Count.b2 138) Numeric.ok_11_138_b2 (by decide +kernel) (by rfl)

private theorem mean11_138 : core data11 dataPacked11 138 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_138_a4 ?_
  refine accept mean11_138_a3 ?_
  refine accept mean11_138_a2 ?_
  refine accept mean11_138_b4 ?_
  refine accept mean11_138_b3 ?_
  refine accept mean11_138_b2 ?_
  simp

private theorem mean11_139_a4 : check data11 dataPacked11 139 (Count.a4 139) = true := numeric_to_check (Count.a4 139) Numeric.ok_11_139_a4 (by decide +kernel) (by rfl)
private theorem mean11_139_a3 : check data11 dataPacked11 139 (Count.a3 139) = true := numeric_to_check (Count.a3 139) Numeric.ok_11_139_a3 (by decide +kernel) (by rfl)
private theorem mean11_139_a2 : check data11 dataPacked11 139 (Count.a2 139) = true := numeric_to_check (Count.a2 139) Numeric.ok_11_139_a2 (by decide +kernel) (by rfl)
private theorem mean11_139_b4 : check data11 dataPacked11 139 (Count.b4 139) = true := numeric_to_check (Count.b4 139) Numeric.ok_11_139_b4 (by decide +kernel) (by rfl)
private theorem mean11_139_b3 : check data11 dataPacked11 139 (Count.b3 139) = true := numeric_to_check (Count.b3 139) Numeric.ok_11_139_b3 (by decide +kernel) (by rfl)
private theorem mean11_139_b2 : check data11 dataPacked11 139 (Count.b2 139) = true := numeric_to_check (Count.b2 139) Numeric.ok_11_139_b2 (by decide +kernel) (by rfl)

private theorem mean11_139 : core data11 dataPacked11 139 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_139_a4 ?_
  refine accept mean11_139_a3 ?_
  refine accept mean11_139_a2 ?_
  refine accept mean11_139_b4 ?_
  refine accept mean11_139_b3 ?_
  refine accept mean11_139_b2 ?_
  simp

private theorem mean11_140_a4 : check data11 dataPacked11 140 (Count.a4 140) = true := numeric_to_check (Count.a4 140) Numeric.ok_11_140_a4 (by decide +kernel) (by rfl)
private theorem mean11_140_a3 : check data11 dataPacked11 140 (Count.a3 140) = true := numeric_to_check (Count.a3 140) Numeric.ok_11_140_a3 (by decide +kernel) (by rfl)
private theorem mean11_140_a2 : check data11 dataPacked11 140 (Count.a2 140) = true := numeric_to_check (Count.a2 140) Numeric.ok_11_140_a2 (by decide +kernel) (by rfl)
private theorem mean11_140_b4 : check data11 dataPacked11 140 (Count.b4 140) = true := numeric_to_check (Count.b4 140) Numeric.ok_11_140_b4 (by decide +kernel) (by rfl)
private theorem mean11_140_b3 : check data11 dataPacked11 140 (Count.b3 140) = true := numeric_to_check (Count.b3 140) Numeric.ok_11_140_b3 (by decide +kernel) (by rfl)
private theorem mean11_140_b2 : check data11 dataPacked11 140 (Count.b2 140) = true := numeric_to_check (Count.b2 140) Numeric.ok_11_140_b2 (by decide +kernel) (by rfl)

private theorem mean11_140 : core data11 dataPacked11 140 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_140_a4 ?_
  refine accept mean11_140_a3 ?_
  refine accept mean11_140_a2 ?_
  refine accept mean11_140_b4 ?_
  refine accept mean11_140_b3 ?_
  refine accept mean11_140_b2 ?_
  simp

private theorem mean11_141_a4 : check data11 dataPacked11 141 (Count.a4 141) = true := numeric_to_check (Count.a4 141) Numeric.ok_11_141_a4 (by decide +kernel) (by rfl)
private theorem mean11_141_a3 : check data11 dataPacked11 141 (Count.a3 141) = true := numeric_to_check (Count.a3 141) Numeric.ok_11_141_a3 (by decide +kernel) (by rfl)
private theorem mean11_141_a2 : check data11 dataPacked11 141 (Count.a2 141) = true := numeric_to_check (Count.a2 141) Numeric.ok_11_141_a2 (by decide +kernel) (by rfl)
private theorem mean11_141_b4 : check data11 dataPacked11 141 (Count.b4 141) = true := numeric_to_check (Count.b4 141) Numeric.ok_11_141_b4 (by decide +kernel) (by rfl)
private theorem mean11_141_b3 : check data11 dataPacked11 141 (Count.b3 141) = true := numeric_to_check (Count.b3 141) Numeric.ok_11_141_b3 (by decide +kernel) (by rfl)
private theorem mean11_141_b2 : check data11 dataPacked11 141 (Count.b2 141) = true := numeric_to_check (Count.b2 141) Numeric.ok_11_141_b2 (by decide +kernel) (by rfl)

private theorem mean11_141 : core data11 dataPacked11 141 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_141_a4 ?_
  refine accept mean11_141_a3 ?_
  refine accept mean11_141_a2 ?_
  refine accept mean11_141_b4 ?_
  refine accept mean11_141_b3 ?_
  refine accept mean11_141_b2 ?_
  simp

private theorem mean11_142_a4 : check data11 dataPacked11 142 (Count.a4 142) = true := numeric_to_check (Count.a4 142) Numeric.ok_11_142_a4 (by decide +kernel) (by rfl)
private theorem mean11_142_a3 : check data11 dataPacked11 142 (Count.a3 142) = true := numeric_to_check (Count.a3 142) Numeric.ok_11_142_a3 (by decide +kernel) (by rfl)
private theorem mean11_142_a2 : check data11 dataPacked11 142 (Count.a2 142) = true := numeric_to_check (Count.a2 142) Numeric.ok_11_142_a2 (by decide +kernel) (by rfl)
private theorem mean11_142_b4 : check data11 dataPacked11 142 (Count.b4 142) = true := numeric_to_check (Count.b4 142) Numeric.ok_11_142_b4 (by decide +kernel) (by rfl)
private theorem mean11_142_b3 : check data11 dataPacked11 142 (Count.b3 142) = true := numeric_to_check (Count.b3 142) Numeric.ok_11_142_b3 (by decide +kernel) (by rfl)
private theorem mean11_142_b2 : check data11 dataPacked11 142 (Count.b2 142) = true := numeric_to_check (Count.b2 142) Numeric.ok_11_142_b2 (by decide +kernel) (by rfl)

private theorem mean11_142 : core data11 dataPacked11 142 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_142_a4 ?_
  refine accept mean11_142_a3 ?_
  refine accept mean11_142_a2 ?_
  refine accept mean11_142_b4 ?_
  refine accept mean11_142_b3 ?_
  refine accept mean11_142_b2 ?_
  simp

private theorem mean11_143_a4 : check data11 dataPacked11 143 (Count.a4 143) = true := numeric_to_check (Count.a4 143) Numeric.ok_11_143_a4 (by decide +kernel) (by rfl)
private theorem mean11_143_a3 : check data11 dataPacked11 143 (Count.a3 143) = true := numeric_to_check (Count.a3 143) Numeric.ok_11_143_a3 (by decide +kernel) (by rfl)
private theorem mean11_143_a2 : check data11 dataPacked11 143 (Count.a2 143) = true := numeric_to_check (Count.a2 143) Numeric.ok_11_143_a2 (by decide +kernel) (by rfl)
private theorem mean11_143_b4 : check data11 dataPacked11 143 (Count.b4 143) = true := numeric_to_check (Count.b4 143) Numeric.ok_11_143_b4 (by decide +kernel) (by rfl)
private theorem mean11_143_b3 : check data11 dataPacked11 143 (Count.b3 143) = true := numeric_to_check (Count.b3 143) Numeric.ok_11_143_b3 (by decide +kernel) (by rfl)
private theorem mean11_143_b2 : check data11 dataPacked11 143 (Count.b2 143) = true := numeric_to_check (Count.b2 143) Numeric.ok_11_143_b2 (by decide +kernel) (by rfl)

private theorem mean11_143 : core data11 dataPacked11 143 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_143_a4 ?_
  refine accept mean11_143_a3 ?_
  refine accept mean11_143_a2 ?_
  refine accept mean11_143_b4 ?_
  refine accept mean11_143_b3 ?_
  refine accept mean11_143_b2 ?_
  simp

theorem spanE11V136 : Segment data11 dataPacked11 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean11_136)
  (single mean11_137))
  (join 138 1 1
  (single mean11_138)
  (single mean11_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean11_140)
  (single mean11_141))
  (join 142 1 1
  (single mean11_142)
  (single mean11_143))))


private theorem mean11_144_a4 : check data11 dataPacked11 144 (Count.a4 144) = true := numeric_to_check (Count.a4 144) Numeric.ok_11_144_a4 (by decide +kernel) (by rfl)
private theorem mean11_144_a3 : check data11 dataPacked11 144 (Count.a3 144) = true := numeric_to_check (Count.a3 144) Numeric.ok_11_144_a3 (by decide +kernel) (by rfl)
private theorem mean11_144_a2 : check data11 dataPacked11 144 (Count.a2 144) = true := numeric_to_check (Count.a2 144) Numeric.ok_11_144_a2 (by decide +kernel) (by rfl)
private theorem mean11_144_b4 : check data11 dataPacked11 144 (Count.b4 144) = true := numeric_to_check (Count.b4 144) Numeric.ok_11_144_b4 (by decide +kernel) (by rfl)
private theorem mean11_144_b3 : check data11 dataPacked11 144 (Count.b3 144) = true := numeric_to_check (Count.b3 144) Numeric.ok_11_144_b3 (by decide +kernel) (by rfl)
private theorem mean11_144_b2 : check data11 dataPacked11 144 (Count.b2 144) = true := numeric_to_check (Count.b2 144) Numeric.ok_11_144_b2 (by decide +kernel) (by rfl)

private theorem mean11_144 : core data11 dataPacked11 144 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_144_a4 ?_
  refine accept mean11_144_a3 ?_
  refine accept mean11_144_a2 ?_
  refine accept mean11_144_b4 ?_
  refine accept mean11_144_b3 ?_
  refine accept mean11_144_b2 ?_
  simp

private theorem mean11_145_a4 : check data11 dataPacked11 145 (Count.a4 145) = true := numeric_to_check (Count.a4 145) Numeric.ok_11_145_a4 (by decide +kernel) (by rfl)
private theorem mean11_145_a3 : check data11 dataPacked11 145 (Count.a3 145) = true := numeric_to_check (Count.a3 145) Numeric.ok_11_145_a3 (by decide +kernel) (by rfl)
private theorem mean11_145_a2 : check data11 dataPacked11 145 (Count.a2 145) = true := numeric_to_check (Count.a2 145) Numeric.ok_11_145_a2 (by decide +kernel) (by rfl)
private theorem mean11_145_b4 : check data11 dataPacked11 145 (Count.b4 145) = true := numeric_to_check (Count.b4 145) Numeric.ok_11_145_b4 (by decide +kernel) (by rfl)
private theorem mean11_145_b3 : check data11 dataPacked11 145 (Count.b3 145) = true := numeric_to_check (Count.b3 145) Numeric.ok_11_145_b3 (by decide +kernel) (by rfl)
private theorem mean11_145_b2 : check data11 dataPacked11 145 (Count.b2 145) = true := numeric_to_check (Count.b2 145) Numeric.ok_11_145_b2 (by decide +kernel) (by rfl)

private theorem mean11_145 : core data11 dataPacked11 145 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_145_a4 ?_
  refine accept mean11_145_a3 ?_
  refine accept mean11_145_a2 ?_
  refine accept mean11_145_b4 ?_
  refine accept mean11_145_b3 ?_
  refine accept mean11_145_b2 ?_
  simp

private theorem mean11_146_a4 : check data11 dataPacked11 146 (Count.a4 146) = true := numeric_to_check (Count.a4 146) Numeric.ok_11_146_a4 (by decide +kernel) (by rfl)
private theorem mean11_146_a3 : check data11 dataPacked11 146 (Count.a3 146) = true := numeric_to_check (Count.a3 146) Numeric.ok_11_146_a3 (by decide +kernel) (by rfl)
private theorem mean11_146_a2 : check data11 dataPacked11 146 (Count.a2 146) = true := numeric_to_check (Count.a2 146) Numeric.ok_11_146_a2 (by decide +kernel) (by rfl)
private theorem mean11_146_b4 : check data11 dataPacked11 146 (Count.b4 146) = true := numeric_to_check (Count.b4 146) Numeric.ok_11_146_b4 (by decide +kernel) (by rfl)
private theorem mean11_146_b3 : check data11 dataPacked11 146 (Count.b3 146) = true := numeric_to_check (Count.b3 146) Numeric.ok_11_146_b3 (by decide +kernel) (by rfl)
private theorem mean11_146_b2 : check data11 dataPacked11 146 (Count.b2 146) = true := numeric_to_check (Count.b2 146) Numeric.ok_11_146_b2 (by decide +kernel) (by rfl)

private theorem mean11_146 : core data11 dataPacked11 146 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_146_a4 ?_
  refine accept mean11_146_a3 ?_
  refine accept mean11_146_a2 ?_
  refine accept mean11_146_b4 ?_
  refine accept mean11_146_b3 ?_
  refine accept mean11_146_b2 ?_
  simp

private theorem mean11_147_a4 : check data11 dataPacked11 147 (Count.a4 147) = true := numeric_to_check (Count.a4 147) Numeric.ok_11_147_a4 (by decide +kernel) (by rfl)
private theorem mean11_147_a3 : check data11 dataPacked11 147 (Count.a3 147) = true := numeric_to_check (Count.a3 147) Numeric.ok_11_147_a3 (by decide +kernel) (by rfl)
private theorem mean11_147_a2 : check data11 dataPacked11 147 (Count.a2 147) = true := numeric_to_check (Count.a2 147) Numeric.ok_11_147_a2 (by decide +kernel) (by rfl)
private theorem mean11_147_b4 : check data11 dataPacked11 147 (Count.b4 147) = true := numeric_to_check (Count.b4 147) Numeric.ok_11_147_b4 (by decide +kernel) (by rfl)
private theorem mean11_147_b3 : check data11 dataPacked11 147 (Count.b3 147) = true := numeric_to_check (Count.b3 147) Numeric.ok_11_147_b3 (by decide +kernel) (by rfl)
private theorem mean11_147_b2 : check data11 dataPacked11 147 (Count.b2 147) = true := numeric_to_check (Count.b2 147) Numeric.ok_11_147_b2 (by decide +kernel) (by rfl)

private theorem mean11_147 : core data11 dataPacked11 147 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_147_a4 ?_
  refine accept mean11_147_a3 ?_
  refine accept mean11_147_a2 ?_
  refine accept mean11_147_b4 ?_
  refine accept mean11_147_b3 ?_
  refine accept mean11_147_b2 ?_
  simp

private theorem mean11_148_a4 : check data11 dataPacked11 148 (Count.a4 148) = true := numeric_to_check (Count.a4 148) Numeric.ok_11_148_a4 (by decide +kernel) (by rfl)
private theorem mean11_148_a3 : check data11 dataPacked11 148 (Count.a3 148) = true := numeric_to_check (Count.a3 148) Numeric.ok_11_148_a3 (by decide +kernel) (by rfl)
private theorem mean11_148_a2 : check data11 dataPacked11 148 (Count.a2 148) = true := numeric_to_check (Count.a2 148) Numeric.ok_11_148_a2 (by decide +kernel) (by rfl)
private theorem mean11_148_b4 : check data11 dataPacked11 148 (Count.b4 148) = true := numeric_to_check (Count.b4 148) Numeric.ok_11_148_b4 (by decide +kernel) (by rfl)
private theorem mean11_148_b3 : check data11 dataPacked11 148 (Count.b3 148) = true := numeric_to_check (Count.b3 148) Numeric.ok_11_148_b3 (by decide +kernel) (by rfl)
private theorem mean11_148_b2 : check data11 dataPacked11 148 (Count.b2 148) = true := numeric_to_check (Count.b2 148) Numeric.ok_11_148_b2 (by decide +kernel) (by rfl)

private theorem mean11_148 : core data11 dataPacked11 148 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_148_a4 ?_
  refine accept mean11_148_a3 ?_
  refine accept mean11_148_a2 ?_
  refine accept mean11_148_b4 ?_
  refine accept mean11_148_b3 ?_
  refine accept mean11_148_b2 ?_
  simp

private theorem mean11_149_a4 : check data11 dataPacked11 149 (Count.a4 149) = true := numeric_to_check (Count.a4 149) Numeric.ok_11_149_a4 (by decide +kernel) (by rfl)
private theorem mean11_149_a3 : check data11 dataPacked11 149 (Count.a3 149) = true := numeric_to_check (Count.a3 149) Numeric.ok_11_149_a3 (by decide +kernel) (by rfl)
private theorem mean11_149_a2 : check data11 dataPacked11 149 (Count.a2 149) = true := numeric_to_check (Count.a2 149) Numeric.ok_11_149_a2 (by decide +kernel) (by rfl)
private theorem mean11_149_b4 : check data11 dataPacked11 149 (Count.b4 149) = true := numeric_to_check (Count.b4 149) Numeric.ok_11_149_b4 (by decide +kernel) (by rfl)
private theorem mean11_149_b3 : check data11 dataPacked11 149 (Count.b3 149) = true := numeric_to_check (Count.b3 149) Numeric.ok_11_149_b3 (by decide +kernel) (by rfl)
private theorem mean11_149_b2 : check data11 dataPacked11 149 (Count.b2 149) = true := numeric_to_check (Count.b2 149) Numeric.ok_11_149_b2 (by decide +kernel) (by rfl)

private theorem mean11_149 : core data11 dataPacked11 149 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_149_a4 ?_
  refine accept mean11_149_a3 ?_
  refine accept mean11_149_a2 ?_
  refine accept mean11_149_b4 ?_
  refine accept mean11_149_b3 ?_
  refine accept mean11_149_b2 ?_
  simp

private theorem mean11_150_a4 : check data11 dataPacked11 150 (Count.a4 150) = true := numeric_to_check (Count.a4 150) Numeric.ok_11_150_a4 (by decide +kernel) (by rfl)
private theorem mean11_150_a3 : check data11 dataPacked11 150 (Count.a3 150) = true := numeric_to_check (Count.a3 150) Numeric.ok_11_150_a3 (by decide +kernel) (by rfl)
private theorem mean11_150_a2 : check data11 dataPacked11 150 (Count.a2 150) = true := numeric_to_check (Count.a2 150) Numeric.ok_11_150_a2 (by decide +kernel) (by rfl)
private theorem mean11_150_b4 : check data11 dataPacked11 150 (Count.b4 150) = true := numeric_to_check (Count.b4 150) Numeric.ok_11_150_b4 (by decide +kernel) (by rfl)
private theorem mean11_150_b3 : check data11 dataPacked11 150 (Count.b3 150) = true := numeric_to_check (Count.b3 150) Numeric.ok_11_150_b3 (by decide +kernel) (by rfl)
private theorem mean11_150_b2 : check data11 dataPacked11 150 (Count.b2 150) = true := numeric_to_check (Count.b2 150) Numeric.ok_11_150_b2 (by decide +kernel) (by rfl)

private theorem mean11_150 : core data11 dataPacked11 150 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_150_a4 ?_
  refine accept mean11_150_a3 ?_
  refine accept mean11_150_a2 ?_
  refine accept mean11_150_b4 ?_
  refine accept mean11_150_b3 ?_
  refine accept mean11_150_b2 ?_
  simp

private theorem mean11_151_a4 : check data11 dataPacked11 151 (Count.a4 151) = true := numeric_to_check (Count.a4 151) Numeric.ok_11_151_a4 (by decide +kernel) (by rfl)
private theorem mean11_151_a3 : check data11 dataPacked11 151 (Count.a3 151) = true := numeric_to_check (Count.a3 151) Numeric.ok_11_151_a3 (by decide +kernel) (by rfl)
private theorem mean11_151_a2 : check data11 dataPacked11 151 (Count.a2 151) = true := numeric_to_check (Count.a2 151) Numeric.ok_11_151_a2 (by decide +kernel) (by rfl)
private theorem mean11_151_b4 : check data11 dataPacked11 151 (Count.b4 151) = true := numeric_to_check (Count.b4 151) Numeric.ok_11_151_b4 (by decide +kernel) (by rfl)
private theorem mean11_151_b3 : check data11 dataPacked11 151 (Count.b3 151) = true := numeric_to_check (Count.b3 151) Numeric.ok_11_151_b3 (by decide +kernel) (by rfl)
private theorem mean11_151_b2 : check data11 dataPacked11 151 (Count.b2 151) = true := numeric_to_check (Count.b2 151) Numeric.ok_11_151_b2 (by decide +kernel) (by rfl)

private theorem mean11_151 : core data11 dataPacked11 151 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_151_a4 ?_
  refine accept mean11_151_a3 ?_
  refine accept mean11_151_a2 ?_
  refine accept mean11_151_b4 ?_
  refine accept mean11_151_b3 ?_
  refine accept mean11_151_b2 ?_
  simp

theorem spanE11V144 : Segment data11 dataPacked11 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean11_144)
  (single mean11_145))
  (join 146 1 1
  (single mean11_146)
  (single mean11_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean11_148)
  (single mean11_149))
  (join 150 1 1
  (single mean11_150)
  (single mean11_151))))


private theorem mean11_152_a4 : check data11 dataPacked11 152 (Count.a4 152) = true := numeric_to_check (Count.a4 152) Numeric.ok_11_152_a4 (by decide +kernel) (by rfl)
private theorem mean11_152_a3 : check data11 dataPacked11 152 (Count.a3 152) = true := numeric_to_check (Count.a3 152) Numeric.ok_11_152_a3 (by decide +kernel) (by rfl)
private theorem mean11_152_a2 : check data11 dataPacked11 152 (Count.a2 152) = true := numeric_to_check (Count.a2 152) Numeric.ok_11_152_a2 (by decide +kernel) (by rfl)
private theorem mean11_152_b4 : check data11 dataPacked11 152 (Count.b4 152) = true := numeric_to_check (Count.b4 152) Numeric.ok_11_152_b4 (by decide +kernel) (by rfl)
private theorem mean11_152_b3 : check data11 dataPacked11 152 (Count.b3 152) = true := numeric_to_check (Count.b3 152) Numeric.ok_11_152_b3 (by decide +kernel) (by rfl)
private theorem mean11_152_b2 : check data11 dataPacked11 152 (Count.b2 152) = true := numeric_to_check (Count.b2 152) Numeric.ok_11_152_b2 (by decide +kernel) (by rfl)

private theorem mean11_152 : core data11 dataPacked11 152 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_152_a4 ?_
  refine accept mean11_152_a3 ?_
  refine accept mean11_152_a2 ?_
  refine accept mean11_152_b4 ?_
  refine accept mean11_152_b3 ?_
  refine accept mean11_152_b2 ?_
  simp

private theorem mean11_153_a4 : check data11 dataPacked11 153 (Count.a4 153) = true := numeric_to_check (Count.a4 153) Numeric.ok_11_153_a4 (by decide +kernel) (by rfl)
private theorem mean11_153_a3 : check data11 dataPacked11 153 (Count.a3 153) = true := numeric_to_check (Count.a3 153) Numeric.ok_11_153_a3 (by decide +kernel) (by rfl)
private theorem mean11_153_a2 : check data11 dataPacked11 153 (Count.a2 153) = true := numeric_to_check (Count.a2 153) Numeric.ok_11_153_a2 (by decide +kernel) (by rfl)
private theorem mean11_153_b4 : check data11 dataPacked11 153 (Count.b4 153) = true := numeric_to_check (Count.b4 153) Numeric.ok_11_153_b4 (by decide +kernel) (by rfl)
private theorem mean11_153_b3 : check data11 dataPacked11 153 (Count.b3 153) = true := numeric_to_check (Count.b3 153) Numeric.ok_11_153_b3 (by decide +kernel) (by rfl)
private theorem mean11_153_b2 : check data11 dataPacked11 153 (Count.b2 153) = true := numeric_to_check (Count.b2 153) Numeric.ok_11_153_b2 (by decide +kernel) (by rfl)

private theorem mean11_153 : core data11 dataPacked11 153 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_153_a4 ?_
  refine accept mean11_153_a3 ?_
  refine accept mean11_153_a2 ?_
  refine accept mean11_153_b4 ?_
  refine accept mean11_153_b3 ?_
  refine accept mean11_153_b2 ?_
  simp

private theorem mean11_154_a4 : check data11 dataPacked11 154 (Count.a4 154) = true := numeric_to_check (Count.a4 154) Numeric.ok_11_154_a4 (by decide +kernel) (by rfl)
private theorem mean11_154_a3 : check data11 dataPacked11 154 (Count.a3 154) = true := numeric_to_check (Count.a3 154) Numeric.ok_11_154_a3 (by decide +kernel) (by rfl)
private theorem mean11_154_a2 : check data11 dataPacked11 154 (Count.a2 154) = true := numeric_to_check (Count.a2 154) Numeric.ok_11_154_a2 (by decide +kernel) (by rfl)
private theorem mean11_154_b4 : check data11 dataPacked11 154 (Count.b4 154) = true := numeric_to_check (Count.b4 154) Numeric.ok_11_154_b4 (by decide +kernel) (by rfl)
private theorem mean11_154_b3 : check data11 dataPacked11 154 (Count.b3 154) = true := numeric_to_check (Count.b3 154) Numeric.ok_11_154_b3 (by decide +kernel) (by rfl)
private theorem mean11_154_b2 : check data11 dataPacked11 154 (Count.b2 154) = true := numeric_to_check (Count.b2 154) Numeric.ok_11_154_b2 (by decide +kernel) (by rfl)

private theorem mean11_154 : core data11 dataPacked11 154 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_154_a4 ?_
  refine accept mean11_154_a3 ?_
  refine accept mean11_154_a2 ?_
  refine accept mean11_154_b4 ?_
  refine accept mean11_154_b3 ?_
  refine accept mean11_154_b2 ?_
  simp

private theorem mean11_155_a4 : check data11 dataPacked11 155 (Count.a4 155) = true := numeric_to_check (Count.a4 155) Numeric.ok_11_155_a4 (by decide +kernel) (by rfl)
private theorem mean11_155_a3 : check data11 dataPacked11 155 (Count.a3 155) = true := numeric_to_check (Count.a3 155) Numeric.ok_11_155_a3 (by decide +kernel) (by rfl)
private theorem mean11_155_a2 : check data11 dataPacked11 155 (Count.a2 155) = true := numeric_to_check (Count.a2 155) Numeric.ok_11_155_a2 (by decide +kernel) (by rfl)
private theorem mean11_155_b4 : check data11 dataPacked11 155 (Count.b4 155) = true := numeric_to_check (Count.b4 155) Numeric.ok_11_155_b4 (by decide +kernel) (by rfl)
private theorem mean11_155_b3 : check data11 dataPacked11 155 (Count.b3 155) = true := numeric_to_check (Count.b3 155) Numeric.ok_11_155_b3 (by decide +kernel) (by rfl)
private theorem mean11_155_b2 : check data11 dataPacked11 155 (Count.b2 155) = true := numeric_to_check (Count.b2 155) Numeric.ok_11_155_b2 (by decide +kernel) (by rfl)

private theorem mean11_155 : core data11 dataPacked11 155 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_155_a4 ?_
  refine accept mean11_155_a3 ?_
  refine accept mean11_155_a2 ?_
  refine accept mean11_155_b4 ?_
  refine accept mean11_155_b3 ?_
  refine accept mean11_155_b2 ?_
  simp

private theorem mean11_156_a4 : check data11 dataPacked11 156 (Count.a4 156) = true := numeric_to_check (Count.a4 156) Numeric.ok_11_156_a4 (by decide +kernel) (by rfl)
private theorem mean11_156_a3 : check data11 dataPacked11 156 (Count.a3 156) = true := numeric_to_check (Count.a3 156) Numeric.ok_11_156_a3 (by decide +kernel) (by rfl)
private theorem mean11_156_a2 : check data11 dataPacked11 156 (Count.a2 156) = true := numeric_to_check (Count.a2 156) Numeric.ok_11_156_a2 (by decide +kernel) (by rfl)
private theorem mean11_156_b4 : check data11 dataPacked11 156 (Count.b4 156) = true := numeric_to_check (Count.b4 156) Numeric.ok_11_156_b4 (by decide +kernel) (by rfl)
private theorem mean11_156_b3 : check data11 dataPacked11 156 (Count.b3 156) = true := numeric_to_check (Count.b3 156) Numeric.ok_11_156_b3 (by decide +kernel) (by rfl)
private theorem mean11_156_b2 : check data11 dataPacked11 156 (Count.b2 156) = true := numeric_to_check (Count.b2 156) Numeric.ok_11_156_b2 (by decide +kernel) (by rfl)

private theorem mean11_156 : core data11 dataPacked11 156 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_156_a4 ?_
  refine accept mean11_156_a3 ?_
  refine accept mean11_156_a2 ?_
  refine accept mean11_156_b4 ?_
  refine accept mean11_156_b3 ?_
  refine accept mean11_156_b2 ?_
  simp

private theorem mean11_157_a4 : check data11 dataPacked11 157 (Count.a4 157) = true := numeric_to_check (Count.a4 157) Numeric.ok_11_157_a4 (by decide +kernel) (by rfl)
private theorem mean11_157_a3 : check data11 dataPacked11 157 (Count.a3 157) = true := numeric_to_check (Count.a3 157) Numeric.ok_11_157_a3 (by decide +kernel) (by rfl)
private theorem mean11_157_a2 : check data11 dataPacked11 157 (Count.a2 157) = true := numeric_to_check (Count.a2 157) Numeric.ok_11_157_a2 (by decide +kernel) (by rfl)
private theorem mean11_157_b4 : check data11 dataPacked11 157 (Count.b4 157) = true := numeric_to_check (Count.b4 157) Numeric.ok_11_157_b4 (by decide +kernel) (by rfl)
private theorem mean11_157_b3 : check data11 dataPacked11 157 (Count.b3 157) = true := numeric_to_check (Count.b3 157) Numeric.ok_11_157_b3 (by decide +kernel) (by rfl)
private theorem mean11_157_b2 : check data11 dataPacked11 157 (Count.b2 157) = true := numeric_to_check (Count.b2 157) Numeric.ok_11_157_b2 (by decide +kernel) (by rfl)

private theorem mean11_157 : core data11 dataPacked11 157 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_157_a4 ?_
  refine accept mean11_157_a3 ?_
  refine accept mean11_157_a2 ?_
  refine accept mean11_157_b4 ?_
  refine accept mean11_157_b3 ?_
  refine accept mean11_157_b2 ?_
  simp

private theorem mean11_158_a4 : check data11 dataPacked11 158 (Count.a4 158) = true := numeric_to_check (Count.a4 158) Numeric.ok_11_158_a4 (by decide +kernel) (by rfl)
private theorem mean11_158_a3 : check data11 dataPacked11 158 (Count.a3 158) = true := numeric_to_check (Count.a3 158) Numeric.ok_11_158_a3 (by decide +kernel) (by rfl)
private theorem mean11_158_a2 : check data11 dataPacked11 158 (Count.a2 158) = true := numeric_to_check (Count.a2 158) Numeric.ok_11_158_a2 (by decide +kernel) (by rfl)
private theorem mean11_158_b4 : check data11 dataPacked11 158 (Count.b4 158) = true := numeric_to_check (Count.b4 158) Numeric.ok_11_158_b4 (by decide +kernel) (by rfl)
private theorem mean11_158_b3 : check data11 dataPacked11 158 (Count.b3 158) = true := numeric_to_check (Count.b3 158) Numeric.ok_11_158_b3 (by decide +kernel) (by rfl)
private theorem mean11_158_b2 : check data11 dataPacked11 158 (Count.b2 158) = true := numeric_to_check (Count.b2 158) Numeric.ok_11_158_b2 (by decide +kernel) (by rfl)

private theorem mean11_158 : core data11 dataPacked11 158 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_158_a4 ?_
  refine accept mean11_158_a3 ?_
  refine accept mean11_158_a2 ?_
  refine accept mean11_158_b4 ?_
  refine accept mean11_158_b3 ?_
  refine accept mean11_158_b2 ?_
  simp

private theorem mean11_159_a4 : check data11 dataPacked11 159 (Count.a4 159) = true := numeric_to_check (Count.a4 159) Numeric.ok_11_159_a4 (by decide +kernel) (by rfl)
private theorem mean11_159_a3 : check data11 dataPacked11 159 (Count.a3 159) = true := numeric_to_check (Count.a3 159) Numeric.ok_11_159_a3 (by decide +kernel) (by rfl)
private theorem mean11_159_a2 : check data11 dataPacked11 159 (Count.a2 159) = true := numeric_to_check (Count.a2 159) Numeric.ok_11_159_a2 (by decide +kernel) (by rfl)
private theorem mean11_159_b4 : check data11 dataPacked11 159 (Count.b4 159) = true := numeric_to_check (Count.b4 159) Numeric.ok_11_159_b4 (by decide +kernel) (by rfl)
private theorem mean11_159_b3 : check data11 dataPacked11 159 (Count.b3 159) = true := numeric_to_check (Count.b3 159) Numeric.ok_11_159_b3 (by decide +kernel) (by rfl)
private theorem mean11_159_b2 : check data11 dataPacked11 159 (Count.b2 159) = true := numeric_to_check (Count.b2 159) Numeric.ok_11_159_b2 (by decide +kernel) (by rfl)

private theorem mean11_159 : core data11 dataPacked11 159 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_159_a4 ?_
  refine accept mean11_159_a3 ?_
  refine accept mean11_159_a2 ?_
  refine accept mean11_159_b4 ?_
  refine accept mean11_159_b3 ?_
  refine accept mean11_159_b2 ?_
  simp

theorem spanE11V152 : Segment data11 dataPacked11 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean11_152)
  (single mean11_153))
  (join 154 1 1
  (single mean11_154)
  (single mean11_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean11_156)
  (single mean11_157))
  (join 158 1 1
  (single mean11_158)
  (single mean11_159))))


private theorem mean11_160_a4 : check data11 dataPacked11 160 (Count.a4 160) = true := numeric_to_check (Count.a4 160) Numeric.ok_11_160_a4 (by decide +kernel) (by rfl)
private theorem mean11_160_a3 : check data11 dataPacked11 160 (Count.a3 160) = true := numeric_to_check (Count.a3 160) Numeric.ok_11_160_a3 (by decide +kernel) (by rfl)
private theorem mean11_160_a2 : check data11 dataPacked11 160 (Count.a2 160) = true := numeric_to_check (Count.a2 160) Numeric.ok_11_160_a2 (by decide +kernel) (by rfl)
private theorem mean11_160_b4 : check data11 dataPacked11 160 (Count.b4 160) = true := numeric_to_check (Count.b4 160) Numeric.ok_11_160_b4 (by decide +kernel) (by rfl)
private theorem mean11_160_b3 : check data11 dataPacked11 160 (Count.b3 160) = true := numeric_to_check (Count.b3 160) Numeric.ok_11_160_b3 (by decide +kernel) (by rfl)
private theorem mean11_160_b2 : check data11 dataPacked11 160 (Count.b2 160) = true := numeric_to_check (Count.b2 160) Numeric.ok_11_160_b2 (by decide +kernel) (by rfl)

private theorem mean11_160 : core data11 dataPacked11 160 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_160_a4 ?_
  refine accept mean11_160_a3 ?_
  refine accept mean11_160_a2 ?_
  refine accept mean11_160_b4 ?_
  refine accept mean11_160_b3 ?_
  refine accept mean11_160_b2 ?_
  simp

private theorem mean11_161_a4 : check data11 dataPacked11 161 (Count.a4 161) = true := numeric_to_check (Count.a4 161) Numeric.ok_11_161_a4 (by decide +kernel) (by rfl)
private theorem mean11_161_a3 : check data11 dataPacked11 161 (Count.a3 161) = true := numeric_to_check (Count.a3 161) Numeric.ok_11_161_a3 (by decide +kernel) (by rfl)
private theorem mean11_161_a2 : check data11 dataPacked11 161 (Count.a2 161) = true := numeric_to_check (Count.a2 161) Numeric.ok_11_161_a2 (by decide +kernel) (by rfl)
private theorem mean11_161_b4 : check data11 dataPacked11 161 (Count.b4 161) = true := numeric_to_check (Count.b4 161) Numeric.ok_11_161_b4 (by decide +kernel) (by rfl)
private theorem mean11_161_b3 : check data11 dataPacked11 161 (Count.b3 161) = true := numeric_to_check (Count.b3 161) Numeric.ok_11_161_b3 (by decide +kernel) (by rfl)
private theorem mean11_161_b2 : check data11 dataPacked11 161 (Count.b2 161) = true := numeric_to_check (Count.b2 161) Numeric.ok_11_161_b2 (by decide +kernel) (by rfl)

private theorem mean11_161 : core data11 dataPacked11 161 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_161_a4 ?_
  refine accept mean11_161_a3 ?_
  refine accept mean11_161_a2 ?_
  refine accept mean11_161_b4 ?_
  refine accept mean11_161_b3 ?_
  refine accept mean11_161_b2 ?_
  simp

private theorem mean11_162_a4 : check data11 dataPacked11 162 (Count.a4 162) = true := numeric_to_check (Count.a4 162) Numeric.ok_11_162_a4 (by decide +kernel) (by rfl)
private theorem mean11_162_a3 : check data11 dataPacked11 162 (Count.a3 162) = true := numeric_to_check (Count.a3 162) Numeric.ok_11_162_a3 (by decide +kernel) (by rfl)
private theorem mean11_162_a2 : check data11 dataPacked11 162 (Count.a2 162) = true := numeric_to_check (Count.a2 162) Numeric.ok_11_162_a2 (by decide +kernel) (by rfl)
private theorem mean11_162_b4 : check data11 dataPacked11 162 (Count.b4 162) = true := numeric_to_check (Count.b4 162) Numeric.ok_11_162_b4 (by decide +kernel) (by rfl)
private theorem mean11_162_b3 : check data11 dataPacked11 162 (Count.b3 162) = true := numeric_to_check (Count.b3 162) Numeric.ok_11_162_b3 (by decide +kernel) (by rfl)
private theorem mean11_162_b2 : check data11 dataPacked11 162 (Count.b2 162) = true := numeric_to_check (Count.b2 162) Numeric.ok_11_162_b2 (by decide +kernel) (by rfl)

private theorem mean11_162 : core data11 dataPacked11 162 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_162_a4 ?_
  refine accept mean11_162_a3 ?_
  refine accept mean11_162_a2 ?_
  refine accept mean11_162_b4 ?_
  refine accept mean11_162_b3 ?_
  refine accept mean11_162_b2 ?_
  simp

private theorem mean11_163_a4 : check data11 dataPacked11 163 (Count.a4 163) = true := numeric_to_check (Count.a4 163) Numeric.ok_11_163_a4 (by decide +kernel) (by rfl)
private theorem mean11_163_a3 : check data11 dataPacked11 163 (Count.a3 163) = true := numeric_to_check (Count.a3 163) Numeric.ok_11_163_a3 (by decide +kernel) (by rfl)
private theorem mean11_163_a2 : check data11 dataPacked11 163 (Count.a2 163) = true := numeric_to_check (Count.a2 163) Numeric.ok_11_163_a2 (by decide +kernel) (by rfl)
private theorem mean11_163_b4 : check data11 dataPacked11 163 (Count.b4 163) = true := numeric_to_check (Count.b4 163) Numeric.ok_11_163_b4 (by decide +kernel) (by rfl)
private theorem mean11_163_b3 : check data11 dataPacked11 163 (Count.b3 163) = true := numeric_to_check (Count.b3 163) Numeric.ok_11_163_b3 (by decide +kernel) (by rfl)
private theorem mean11_163_b2 : check data11 dataPacked11 163 (Count.b2 163) = true := numeric_to_check (Count.b2 163) Numeric.ok_11_163_b2 (by decide +kernel) (by rfl)

private theorem mean11_163 : core data11 dataPacked11 163 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_163_a4 ?_
  refine accept mean11_163_a3 ?_
  refine accept mean11_163_a2 ?_
  refine accept mean11_163_b4 ?_
  refine accept mean11_163_b3 ?_
  refine accept mean11_163_b2 ?_
  simp

private theorem mean11_164_a4 : check data11 dataPacked11 164 (Count.a4 164) = true := numeric_to_check (Count.a4 164) Numeric.ok_11_164_a4 (by decide +kernel) (by rfl)
private theorem mean11_164_a3 : check data11 dataPacked11 164 (Count.a3 164) = true := numeric_to_check (Count.a3 164) Numeric.ok_11_164_a3 (by decide +kernel) (by rfl)
private theorem mean11_164_a2 : check data11 dataPacked11 164 (Count.a2 164) = true := numeric_to_check (Count.a2 164) Numeric.ok_11_164_a2 (by decide +kernel) (by rfl)
private theorem mean11_164_b4 : check data11 dataPacked11 164 (Count.b4 164) = true := numeric_to_check (Count.b4 164) Numeric.ok_11_164_b4 (by decide +kernel) (by rfl)
private theorem mean11_164_b3 : check data11 dataPacked11 164 (Count.b3 164) = true := numeric_to_check (Count.b3 164) Numeric.ok_11_164_b3 (by decide +kernel) (by rfl)
private theorem mean11_164_b2 : check data11 dataPacked11 164 (Count.b2 164) = true := numeric_to_check (Count.b2 164) Numeric.ok_11_164_b2 (by decide +kernel) (by rfl)

private theorem mean11_164 : core data11 dataPacked11 164 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_164_a4 ?_
  refine accept mean11_164_a3 ?_
  refine accept mean11_164_a2 ?_
  refine accept mean11_164_b4 ?_
  refine accept mean11_164_b3 ?_
  refine accept mean11_164_b2 ?_
  simp

private theorem mean11_165_a4 : check data11 dataPacked11 165 (Count.a4 165) = true := numeric_to_check (Count.a4 165) Numeric.ok_11_165_a4 (by decide +kernel) (by rfl)
private theorem mean11_165_a3 : check data11 dataPacked11 165 (Count.a3 165) = true := numeric_to_check (Count.a3 165) Numeric.ok_11_165_a3 (by decide +kernel) (by rfl)
private theorem mean11_165_a2 : check data11 dataPacked11 165 (Count.a2 165) = true := numeric_to_check (Count.a2 165) Numeric.ok_11_165_a2 (by decide +kernel) (by rfl)
private theorem mean11_165_b4 : check data11 dataPacked11 165 (Count.b4 165) = true := numeric_to_check (Count.b4 165) Numeric.ok_11_165_b4 (by decide +kernel) (by rfl)
private theorem mean11_165_b3 : check data11 dataPacked11 165 (Count.b3 165) = true := numeric_to_check (Count.b3 165) Numeric.ok_11_165_b3 (by decide +kernel) (by rfl)
private theorem mean11_165_b2 : check data11 dataPacked11 165 (Count.b2 165) = true := numeric_to_check (Count.b2 165) Numeric.ok_11_165_b2 (by decide +kernel) (by rfl)

private theorem mean11_165 : core data11 dataPacked11 165 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_165_a4 ?_
  refine accept mean11_165_a3 ?_
  refine accept mean11_165_a2 ?_
  refine accept mean11_165_b4 ?_
  refine accept mean11_165_b3 ?_
  refine accept mean11_165_b2 ?_
  simp

private theorem mean11_166_a4 : check data11 dataPacked11 166 (Count.a4 166) = true := numeric_to_check (Count.a4 166) Numeric.ok_11_166_a4 (by decide +kernel) (by rfl)
private theorem mean11_166_a3 : check data11 dataPacked11 166 (Count.a3 166) = true := numeric_to_check (Count.a3 166) Numeric.ok_11_166_a3 (by decide +kernel) (by rfl)
private theorem mean11_166_a2 : check data11 dataPacked11 166 (Count.a2 166) = true := numeric_to_check (Count.a2 166) Numeric.ok_11_166_a2 (by decide +kernel) (by rfl)
private theorem mean11_166_b4 : check data11 dataPacked11 166 (Count.b4 166) = true := numeric_to_check (Count.b4 166) Numeric.ok_11_166_b4 (by decide +kernel) (by rfl)
private theorem mean11_166_b3 : check data11 dataPacked11 166 (Count.b3 166) = true := numeric_to_check (Count.b3 166) Numeric.ok_11_166_b3 (by decide +kernel) (by rfl)
private theorem mean11_166_b2 : check data11 dataPacked11 166 (Count.b2 166) = true := numeric_to_check (Count.b2 166) Numeric.ok_11_166_b2 (by decide +kernel) (by rfl)

private theorem mean11_166 : core data11 dataPacked11 166 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_166_a4 ?_
  refine accept mean11_166_a3 ?_
  refine accept mean11_166_a2 ?_
  refine accept mean11_166_b4 ?_
  refine accept mean11_166_b3 ?_
  refine accept mean11_166_b2 ?_
  simp

private theorem mean11_167_a4 : check data11 dataPacked11 167 (Count.a4 167) = true := numeric_to_check (Count.a4 167) Numeric.ok_11_167_a4 (by decide +kernel) (by rfl)
private theorem mean11_167_a3 : check data11 dataPacked11 167 (Count.a3 167) = true := numeric_to_check (Count.a3 167) Numeric.ok_11_167_a3 (by decide +kernel) (by rfl)
private theorem mean11_167_a2 : check data11 dataPacked11 167 (Count.a2 167) = true := numeric_to_check (Count.a2 167) Numeric.ok_11_167_a2 (by decide +kernel) (by rfl)
private theorem mean11_167_b4 : check data11 dataPacked11 167 (Count.b4 167) = true := numeric_to_check (Count.b4 167) Numeric.ok_11_167_b4 (by decide +kernel) (by rfl)
private theorem mean11_167_b3 : check data11 dataPacked11 167 (Count.b3 167) = true := numeric_to_check (Count.b3 167) Numeric.ok_11_167_b3 (by decide +kernel) (by rfl)
private theorem mean11_167_b2 : check data11 dataPacked11 167 (Count.b2 167) = true := numeric_to_check (Count.b2 167) Numeric.ok_11_167_b2 (by decide +kernel) (by rfl)

private theorem mean11_167 : core data11 dataPacked11 167 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_167_a4 ?_
  refine accept mean11_167_a3 ?_
  refine accept mean11_167_a2 ?_
  refine accept mean11_167_b4 ?_
  refine accept mean11_167_b3 ?_
  refine accept mean11_167_b2 ?_
  simp

theorem spanE11V160 : Segment data11 dataPacked11 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean11_160)
  (single mean11_161))
  (join 162 1 1
  (single mean11_162)
  (single mean11_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean11_164)
  (single mean11_165))
  (join 166 1 1
  (single mean11_166)
  (single mean11_167))))


private theorem mean11_168_a4 : check data11 dataPacked11 168 (Count.a4 168) = true := numeric_to_check (Count.a4 168) Numeric.ok_11_168_a4 (by decide +kernel) (by rfl)
private theorem mean11_168_a3 : check data11 dataPacked11 168 (Count.a3 168) = true := numeric_to_check (Count.a3 168) Numeric.ok_11_168_a3 (by decide +kernel) (by rfl)
private theorem mean11_168_a2 : check data11 dataPacked11 168 (Count.a2 168) = true := numeric_to_check (Count.a2 168) Numeric.ok_11_168_a2 (by decide +kernel) (by rfl)
private theorem mean11_168_b4 : check data11 dataPacked11 168 (Count.b4 168) = true := numeric_to_check (Count.b4 168) Numeric.ok_11_168_b4 (by decide +kernel) (by rfl)
private theorem mean11_168_b3 : check data11 dataPacked11 168 (Count.b3 168) = true := numeric_to_check (Count.b3 168) Numeric.ok_11_168_b3 (by decide +kernel) (by rfl)
private theorem mean11_168_b2 : check data11 dataPacked11 168 (Count.b2 168) = true := numeric_to_check (Count.b2 168) Numeric.ok_11_168_b2 (by decide +kernel) (by rfl)

private theorem mean11_168 : core data11 dataPacked11 168 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_168_a4 ?_
  refine accept mean11_168_a3 ?_
  refine accept mean11_168_a2 ?_
  refine accept mean11_168_b4 ?_
  refine accept mean11_168_b3 ?_
  refine accept mean11_168_b2 ?_
  simp

private theorem mean11_169_a4 : check data11 dataPacked11 169 (Count.a4 169) = true := numeric_to_check (Count.a4 169) Numeric.ok_11_169_a4 (by decide +kernel) (by rfl)
private theorem mean11_169_a3 : check data11 dataPacked11 169 (Count.a3 169) = true := numeric_to_check (Count.a3 169) Numeric.ok_11_169_a3 (by decide +kernel) (by rfl)
private theorem mean11_169_a2 : check data11 dataPacked11 169 (Count.a2 169) = true := numeric_to_check (Count.a2 169) Numeric.ok_11_169_a2 (by decide +kernel) (by rfl)
private theorem mean11_169_b4 : check data11 dataPacked11 169 (Count.b4 169) = true := numeric_to_check (Count.b4 169) Numeric.ok_11_169_b4 (by decide +kernel) (by rfl)
private theorem mean11_169_b3 : check data11 dataPacked11 169 (Count.b3 169) = true := numeric_to_check (Count.b3 169) Numeric.ok_11_169_b3 (by decide +kernel) (by rfl)
private theorem mean11_169_b2 : check data11 dataPacked11 169 (Count.b2 169) = true := numeric_to_check (Count.b2 169) Numeric.ok_11_169_b2 (by decide +kernel) (by rfl)

private theorem mean11_169 : core data11 dataPacked11 169 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_169_a4 ?_
  refine accept mean11_169_a3 ?_
  refine accept mean11_169_a2 ?_
  refine accept mean11_169_b4 ?_
  refine accept mean11_169_b3 ?_
  refine accept mean11_169_b2 ?_
  simp

private theorem mean11_170_a4 : check data11 dataPacked11 170 (Count.a4 170) = true := numeric_to_check (Count.a4 170) Numeric.ok_11_170_a4 (by decide +kernel) (by rfl)
private theorem mean11_170_a3 : check data11 dataPacked11 170 (Count.a3 170) = true := numeric_to_check (Count.a3 170) Numeric.ok_11_170_a3 (by decide +kernel) (by rfl)
private theorem mean11_170_a2 : check data11 dataPacked11 170 (Count.a2 170) = true := numeric_to_check (Count.a2 170) Numeric.ok_11_170_a2 (by decide +kernel) (by rfl)
private theorem mean11_170_b4 : check data11 dataPacked11 170 (Count.b4 170) = true := numeric_to_check (Count.b4 170) Numeric.ok_11_170_b4 (by decide +kernel) (by rfl)
private theorem mean11_170_b3 : check data11 dataPacked11 170 (Count.b3 170) = true := numeric_to_check (Count.b3 170) Numeric.ok_11_170_b3 (by decide +kernel) (by rfl)
private theorem mean11_170_b2 : check data11 dataPacked11 170 (Count.b2 170) = true := numeric_to_check (Count.b2 170) Numeric.ok_11_170_b2 (by decide +kernel) (by rfl)

private theorem mean11_170 : core data11 dataPacked11 170 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_170_a4 ?_
  refine accept mean11_170_a3 ?_
  refine accept mean11_170_a2 ?_
  refine accept mean11_170_b4 ?_
  refine accept mean11_170_b3 ?_
  refine accept mean11_170_b2 ?_
  simp

private theorem mean11_171_a4 : check data11 dataPacked11 171 (Count.a4 171) = true := numeric_to_check (Count.a4 171) Numeric.ok_11_171_a4 (by decide +kernel) (by rfl)
private theorem mean11_171_a3 : check data11 dataPacked11 171 (Count.a3 171) = true := numeric_to_check (Count.a3 171) Numeric.ok_11_171_a3 (by decide +kernel) (by rfl)
private theorem mean11_171_a2 : check data11 dataPacked11 171 (Count.a2 171) = true := numeric_to_check (Count.a2 171) Numeric.ok_11_171_a2 (by decide +kernel) (by rfl)
private theorem mean11_171_b4 : check data11 dataPacked11 171 (Count.b4 171) = true := numeric_to_check (Count.b4 171) Numeric.ok_11_171_b4 (by decide +kernel) (by rfl)
private theorem mean11_171_b3 : check data11 dataPacked11 171 (Count.b3 171) = true := numeric_to_check (Count.b3 171) Numeric.ok_11_171_b3 (by decide +kernel) (by rfl)
private theorem mean11_171_b2 : check data11 dataPacked11 171 (Count.b2 171) = true := numeric_to_check (Count.b2 171) Numeric.ok_11_171_b2 (by decide +kernel) (by rfl)

private theorem mean11_171 : core data11 dataPacked11 171 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_171_a4 ?_
  refine accept mean11_171_a3 ?_
  refine accept mean11_171_a2 ?_
  refine accept mean11_171_b4 ?_
  refine accept mean11_171_b3 ?_
  refine accept mean11_171_b2 ?_
  simp

private theorem mean11_172_a4 : check data11 dataPacked11 172 (Count.a4 172) = true := numeric_to_check (Count.a4 172) Numeric.ok_11_172_a4 (by decide +kernel) (by rfl)
private theorem mean11_172_a3 : check data11 dataPacked11 172 (Count.a3 172) = true := numeric_to_check (Count.a3 172) Numeric.ok_11_172_a3 (by decide +kernel) (by rfl)
private theorem mean11_172_a2 : check data11 dataPacked11 172 (Count.a2 172) = true := numeric_to_check (Count.a2 172) Numeric.ok_11_172_a2 (by decide +kernel) (by rfl)
private theorem mean11_172_b4 : check data11 dataPacked11 172 (Count.b4 172) = true := numeric_to_check (Count.b4 172) Numeric.ok_11_172_b4 (by decide +kernel) (by rfl)
private theorem mean11_172_b3 : check data11 dataPacked11 172 (Count.b3 172) = true := numeric_to_check (Count.b3 172) Numeric.ok_11_172_b3 (by decide +kernel) (by rfl)
private theorem mean11_172_b2 : check data11 dataPacked11 172 (Count.b2 172) = true := numeric_to_check (Count.b2 172) Numeric.ok_11_172_b2 (by decide +kernel) (by rfl)

private theorem mean11_172 : core data11 dataPacked11 172 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_172_a4 ?_
  refine accept mean11_172_a3 ?_
  refine accept mean11_172_a2 ?_
  refine accept mean11_172_b4 ?_
  refine accept mean11_172_b3 ?_
  refine accept mean11_172_b2 ?_
  simp

private theorem mean11_173_a4 : check data11 dataPacked11 173 (Count.a4 173) = true := numeric_to_check (Count.a4 173) Numeric.ok_11_173_a4 (by decide +kernel) (by rfl)
private theorem mean11_173_a3 : check data11 dataPacked11 173 (Count.a3 173) = true := numeric_to_check (Count.a3 173) Numeric.ok_11_173_a3 (by decide +kernel) (by rfl)
private theorem mean11_173_a2 : check data11 dataPacked11 173 (Count.a2 173) = true := numeric_to_check (Count.a2 173) Numeric.ok_11_173_a2 (by decide +kernel) (by rfl)
private theorem mean11_173_b4 : check data11 dataPacked11 173 (Count.b4 173) = true := numeric_to_check (Count.b4 173) Numeric.ok_11_173_b4 (by decide +kernel) (by rfl)
private theorem mean11_173_b3 : check data11 dataPacked11 173 (Count.b3 173) = true := numeric_to_check (Count.b3 173) Numeric.ok_11_173_b3 (by decide +kernel) (by rfl)
private theorem mean11_173_b2 : check data11 dataPacked11 173 (Count.b2 173) = true := numeric_to_check (Count.b2 173) Numeric.ok_11_173_b2 (by decide +kernel) (by rfl)

private theorem mean11_173 : core data11 dataPacked11 173 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_173_a4 ?_
  refine accept mean11_173_a3 ?_
  refine accept mean11_173_a2 ?_
  refine accept mean11_173_b4 ?_
  refine accept mean11_173_b3 ?_
  refine accept mean11_173_b2 ?_
  simp

private theorem mean11_174_a4 : check data11 dataPacked11 174 (Count.a4 174) = true := numeric_to_check (Count.a4 174) Numeric.ok_11_174_a4 (by decide +kernel) (by rfl)
private theorem mean11_174_a3 : check data11 dataPacked11 174 (Count.a3 174) = true := numeric_to_check (Count.a3 174) Numeric.ok_11_174_a3 (by decide +kernel) (by rfl)
private theorem mean11_174_a2 : check data11 dataPacked11 174 (Count.a2 174) = true := numeric_to_check (Count.a2 174) Numeric.ok_11_174_a2 (by decide +kernel) (by rfl)
private theorem mean11_174_b4 : check data11 dataPacked11 174 (Count.b4 174) = true := numeric_to_check (Count.b4 174) Numeric.ok_11_174_b4 (by decide +kernel) (by rfl)
private theorem mean11_174_b3 : check data11 dataPacked11 174 (Count.b3 174) = true := numeric_to_check (Count.b3 174) Numeric.ok_11_174_b3 (by decide +kernel) (by rfl)
private theorem mean11_174_b2 : check data11 dataPacked11 174 (Count.b2 174) = true := numeric_to_check (Count.b2 174) Numeric.ok_11_174_b2 (by decide +kernel) (by rfl)

private theorem mean11_174 : core data11 dataPacked11 174 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_174_a4 ?_
  refine accept mean11_174_a3 ?_
  refine accept mean11_174_a2 ?_
  refine accept mean11_174_b4 ?_
  refine accept mean11_174_b3 ?_
  refine accept mean11_174_b2 ?_
  simp

private theorem mean11_175_a4 : check data11 dataPacked11 175 (Count.a4 175) = true := numeric_to_check (Count.a4 175) Numeric.ok_11_175_a4 (by decide +kernel) (by rfl)
private theorem mean11_175_a3 : check data11 dataPacked11 175 (Count.a3 175) = true := numeric_to_check (Count.a3 175) Numeric.ok_11_175_a3 (by decide +kernel) (by rfl)
private theorem mean11_175_a2 : check data11 dataPacked11 175 (Count.a2 175) = true := numeric_to_check (Count.a2 175) Numeric.ok_11_175_a2 (by decide +kernel) (by rfl)
private theorem mean11_175_b4 : check data11 dataPacked11 175 (Count.b4 175) = true := numeric_to_check (Count.b4 175) Numeric.ok_11_175_b4 (by decide +kernel) (by rfl)
private theorem mean11_175_b3 : check data11 dataPacked11 175 (Count.b3 175) = true := numeric_to_check (Count.b3 175) Numeric.ok_11_175_b3 (by decide +kernel) (by rfl)
private theorem mean11_175_b2 : check data11 dataPacked11 175 (Count.b2 175) = true := numeric_to_check (Count.b2 175) Numeric.ok_11_175_b2 (by decide +kernel) (by rfl)

private theorem mean11_175 : core data11 dataPacked11 175 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_175_a4 ?_
  refine accept mean11_175_a3 ?_
  refine accept mean11_175_a2 ?_
  refine accept mean11_175_b4 ?_
  refine accept mean11_175_b3 ?_
  refine accept mean11_175_b2 ?_
  simp

theorem spanE11V168 : Segment data11 dataPacked11 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean11_168)
  (single mean11_169))
  (join 170 1 1
  (single mean11_170)
  (single mean11_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean11_172)
  (single mean11_173))
  (join 174 1 1
  (single mean11_174)
  (single mean11_175))))


private theorem mean11_176_a4 : check data11 dataPacked11 176 (Count.a4 176) = true := numeric_to_check (Count.a4 176) Numeric.ok_11_176_a4 (by decide +kernel) (by rfl)
private theorem mean11_176_a3 : check data11 dataPacked11 176 (Count.a3 176) = true := numeric_to_check (Count.a3 176) Numeric.ok_11_176_a3 (by decide +kernel) (by rfl)
private theorem mean11_176_a2 : check data11 dataPacked11 176 (Count.a2 176) = true := numeric_to_check (Count.a2 176) Numeric.ok_11_176_a2 (by decide +kernel) (by rfl)
private theorem mean11_176_b4 : check data11 dataPacked11 176 (Count.b4 176) = true := numeric_to_check (Count.b4 176) Numeric.ok_11_176_b4 (by decide +kernel) (by rfl)
private theorem mean11_176_b3 : check data11 dataPacked11 176 (Count.b3 176) = true := numeric_to_check (Count.b3 176) Numeric.ok_11_176_b3 (by decide +kernel) (by rfl)
private theorem mean11_176_b2 : check data11 dataPacked11 176 (Count.b2 176) = true := numeric_to_check (Count.b2 176) Numeric.ok_11_176_b2 (by decide +kernel) (by rfl)

private theorem mean11_176 : core data11 dataPacked11 176 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_176_a4 ?_
  refine accept mean11_176_a3 ?_
  refine accept mean11_176_a2 ?_
  refine accept mean11_176_b4 ?_
  refine accept mean11_176_b3 ?_
  refine accept mean11_176_b2 ?_
  simp

private theorem mean11_177_a4 : check data11 dataPacked11 177 (Count.a4 177) = true := numeric_to_check (Count.a4 177) Numeric.ok_11_177_a4 (by decide +kernel) (by rfl)
private theorem mean11_177_a3 : check data11 dataPacked11 177 (Count.a3 177) = true := numeric_to_check (Count.a3 177) Numeric.ok_11_177_a3 (by decide +kernel) (by rfl)
private theorem mean11_177_a2 : check data11 dataPacked11 177 (Count.a2 177) = true := numeric_to_check (Count.a2 177) Numeric.ok_11_177_a2 (by decide +kernel) (by rfl)
private theorem mean11_177_b4 : check data11 dataPacked11 177 (Count.b4 177) = true := numeric_to_check (Count.b4 177) Numeric.ok_11_177_b4 (by decide +kernel) (by rfl)
private theorem mean11_177_b3 : check data11 dataPacked11 177 (Count.b3 177) = true := numeric_to_check (Count.b3 177) Numeric.ok_11_177_b3 (by decide +kernel) (by rfl)
private theorem mean11_177_b2 : check data11 dataPacked11 177 (Count.b2 177) = true := numeric_to_check (Count.b2 177) Numeric.ok_11_177_b2 (by decide +kernel) (by rfl)

private theorem mean11_177 : core data11 dataPacked11 177 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_177_a4 ?_
  refine accept mean11_177_a3 ?_
  refine accept mean11_177_a2 ?_
  refine accept mean11_177_b4 ?_
  refine accept mean11_177_b3 ?_
  refine accept mean11_177_b2 ?_
  simp

private theorem mean11_178_a4 : check data11 dataPacked11 178 (Count.a4 178) = true := numeric_to_check (Count.a4 178) Numeric.ok_11_178_a4 (by decide +kernel) (by rfl)
private theorem mean11_178_a3 : check data11 dataPacked11 178 (Count.a3 178) = true := numeric_to_check (Count.a3 178) Numeric.ok_11_178_a3 (by decide +kernel) (by rfl)
private theorem mean11_178_a2 : check data11 dataPacked11 178 (Count.a2 178) = true := numeric_to_check (Count.a2 178) Numeric.ok_11_178_a2 (by decide +kernel) (by rfl)
private theorem mean11_178_b4 : check data11 dataPacked11 178 (Count.b4 178) = true := numeric_to_check (Count.b4 178) Numeric.ok_11_178_b4 (by decide +kernel) (by rfl)
private theorem mean11_178_b3 : check data11 dataPacked11 178 (Count.b3 178) = true := numeric_to_check (Count.b3 178) Numeric.ok_11_178_b3 (by decide +kernel) (by rfl)
private theorem mean11_178_b2 : check data11 dataPacked11 178 (Count.b2 178) = true := numeric_to_check (Count.b2 178) Numeric.ok_11_178_b2 (by decide +kernel) (by rfl)

private theorem mean11_178 : core data11 dataPacked11 178 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_178_a4 ?_
  refine accept mean11_178_a3 ?_
  refine accept mean11_178_a2 ?_
  refine accept mean11_178_b4 ?_
  refine accept mean11_178_b3 ?_
  refine accept mean11_178_b2 ?_
  simp

private theorem mean11_179_a4 : check data11 dataPacked11 179 (Count.a4 179) = true := numeric_to_check (Count.a4 179) Numeric.ok_11_179_a4 (by decide +kernel) (by rfl)
private theorem mean11_179_a3 : check data11 dataPacked11 179 (Count.a3 179) = true := numeric_to_check (Count.a3 179) Numeric.ok_11_179_a3 (by decide +kernel) (by rfl)
private theorem mean11_179_a2 : check data11 dataPacked11 179 (Count.a2 179) = true := numeric_to_check (Count.a2 179) Numeric.ok_11_179_a2 (by decide +kernel) (by rfl)
private theorem mean11_179_b4 : check data11 dataPacked11 179 (Count.b4 179) = true := numeric_to_check (Count.b4 179) Numeric.ok_11_179_b4 (by decide +kernel) (by rfl)
private theorem mean11_179_b3 : check data11 dataPacked11 179 (Count.b3 179) = true := numeric_to_check (Count.b3 179) Numeric.ok_11_179_b3 (by decide +kernel) (by rfl)
private theorem mean11_179_b2 : check data11 dataPacked11 179 (Count.b2 179) = true := numeric_to_check (Count.b2 179) Numeric.ok_11_179_b2 (by decide +kernel) (by rfl)

private theorem mean11_179 : core data11 dataPacked11 179 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_179_a4 ?_
  refine accept mean11_179_a3 ?_
  refine accept mean11_179_a2 ?_
  refine accept mean11_179_b4 ?_
  refine accept mean11_179_b3 ?_
  refine accept mean11_179_b2 ?_
  simp

private theorem mean11_180_a4 : check data11 dataPacked11 180 (Count.a4 180) = true := numeric_to_check (Count.a4 180) Numeric.ok_11_180_a4 (by decide +kernel) (by rfl)
private theorem mean11_180_a3 : check data11 dataPacked11 180 (Count.a3 180) = true := numeric_to_check (Count.a3 180) Numeric.ok_11_180_a3 (by decide +kernel) (by rfl)
private theorem mean11_180_a2 : check data11 dataPacked11 180 (Count.a2 180) = true := numeric_to_check (Count.a2 180) Numeric.ok_11_180_a2 (by decide +kernel) (by rfl)
private theorem mean11_180_b4 : check data11 dataPacked11 180 (Count.b4 180) = true := numeric_to_check (Count.b4 180) Numeric.ok_11_180_b4 (by decide +kernel) (by rfl)
private theorem mean11_180_b3 : check data11 dataPacked11 180 (Count.b3 180) = true := numeric_to_check (Count.b3 180) Numeric.ok_11_180_b3 (by decide +kernel) (by rfl)
private theorem mean11_180_b2 : check data11 dataPacked11 180 (Count.b2 180) = true := numeric_to_check (Count.b2 180) Numeric.ok_11_180_b2 (by decide +kernel) (by rfl)

private theorem mean11_180 : core data11 dataPacked11 180 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_180_a4 ?_
  refine accept mean11_180_a3 ?_
  refine accept mean11_180_a2 ?_
  refine accept mean11_180_b4 ?_
  refine accept mean11_180_b3 ?_
  refine accept mean11_180_b2 ?_
  simp

private theorem mean11_181_a4 : check data11 dataPacked11 181 (Count.a4 181) = true := numeric_to_check (Count.a4 181) Numeric.ok_11_181_a4 (by decide +kernel) (by rfl)
private theorem mean11_181_a3 : check data11 dataPacked11 181 (Count.a3 181) = true := numeric_to_check (Count.a3 181) Numeric.ok_11_181_a3 (by decide +kernel) (by rfl)
private theorem mean11_181_a2 : check data11 dataPacked11 181 (Count.a2 181) = true := numeric_to_check (Count.a2 181) Numeric.ok_11_181_a2 (by decide +kernel) (by rfl)
private theorem mean11_181_b4 : check data11 dataPacked11 181 (Count.b4 181) = true := numeric_to_check (Count.b4 181) Numeric.ok_11_181_b4 (by decide +kernel) (by rfl)
private theorem mean11_181_b3 : check data11 dataPacked11 181 (Count.b3 181) = true := numeric_to_check (Count.b3 181) Numeric.ok_11_181_b3 (by decide +kernel) (by rfl)
private theorem mean11_181_b2 : check data11 dataPacked11 181 (Count.b2 181) = true := numeric_to_check (Count.b2 181) Numeric.ok_11_181_b2 (by decide +kernel) (by rfl)

private theorem mean11_181 : core data11 dataPacked11 181 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_181_a4 ?_
  refine accept mean11_181_a3 ?_
  refine accept mean11_181_a2 ?_
  refine accept mean11_181_b4 ?_
  refine accept mean11_181_b3 ?_
  refine accept mean11_181_b2 ?_
  simp

private theorem mean11_182_a4 : check data11 dataPacked11 182 (Count.a4 182) = true := numeric_to_check (Count.a4 182) Numeric.ok_11_182_a4 (by decide +kernel) (by rfl)
private theorem mean11_182_a3 : check data11 dataPacked11 182 (Count.a3 182) = true := numeric_to_check (Count.a3 182) Numeric.ok_11_182_a3 (by decide +kernel) (by rfl)
private theorem mean11_182_a2 : check data11 dataPacked11 182 (Count.a2 182) = true := numeric_to_check (Count.a2 182) Numeric.ok_11_182_a2 (by decide +kernel) (by rfl)
private theorem mean11_182_b4 : check data11 dataPacked11 182 (Count.b4 182) = true := numeric_to_check (Count.b4 182) Numeric.ok_11_182_b4 (by decide +kernel) (by rfl)
private theorem mean11_182_b3 : check data11 dataPacked11 182 (Count.b3 182) = true := numeric_to_check (Count.b3 182) Numeric.ok_11_182_b3 (by decide +kernel) (by rfl)
private theorem mean11_182_b2 : check data11 dataPacked11 182 (Count.b2 182) = true := numeric_to_check (Count.b2 182) Numeric.ok_11_182_b2 (by decide +kernel) (by rfl)

private theorem mean11_182 : core data11 dataPacked11 182 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_182_a4 ?_
  refine accept mean11_182_a3 ?_
  refine accept mean11_182_a2 ?_
  refine accept mean11_182_b4 ?_
  refine accept mean11_182_b3 ?_
  refine accept mean11_182_b2 ?_
  simp

private theorem mean11_183_a4 : check data11 dataPacked11 183 (Count.a4 183) = true := numeric_to_check (Count.a4 183) Numeric.ok_11_183_a4 (by decide +kernel) (by rfl)
private theorem mean11_183_a3 : check data11 dataPacked11 183 (Count.a3 183) = true := numeric_to_check (Count.a3 183) Numeric.ok_11_183_a3 (by decide +kernel) (by rfl)
private theorem mean11_183_a2 : check data11 dataPacked11 183 (Count.a2 183) = true := numeric_to_check (Count.a2 183) Numeric.ok_11_183_a2 (by decide +kernel) (by rfl)
private theorem mean11_183_b4 : check data11 dataPacked11 183 (Count.b4 183) = true := numeric_to_check (Count.b4 183) Numeric.ok_11_183_b4 (by decide +kernel) (by rfl)
private theorem mean11_183_b3 : check data11 dataPacked11 183 (Count.b3 183) = true := numeric_to_check (Count.b3 183) Numeric.ok_11_183_b3 (by decide +kernel) (by rfl)
private theorem mean11_183_b2 : check data11 dataPacked11 183 (Count.b2 183) = true := numeric_to_check (Count.b2 183) Numeric.ok_11_183_b2 (by decide +kernel) (by rfl)

private theorem mean11_183 : core data11 dataPacked11 183 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_183_a4 ?_
  refine accept mean11_183_a3 ?_
  refine accept mean11_183_a2 ?_
  refine accept mean11_183_b4 ?_
  refine accept mean11_183_b3 ?_
  refine accept mean11_183_b2 ?_
  simp

theorem spanE11V176 : Segment data11 dataPacked11 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean11_176)
  (single mean11_177))
  (join 178 1 1
  (single mean11_178)
  (single mean11_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean11_180)
  (single mean11_181))
  (join 182 1 1
  (single mean11_182)
  (single mean11_183))))


private theorem mean11_184_a4 : check data11 dataPacked11 184 (Count.a4 184) = true := numeric_to_check (Count.a4 184) Numeric.ok_11_184_a4 (by decide +kernel) (by rfl)
private theorem mean11_184_a3 : check data11 dataPacked11 184 (Count.a3 184) = true := numeric_to_check (Count.a3 184) Numeric.ok_11_184_a3 (by decide +kernel) (by rfl)
private theorem mean11_184_a2 : check data11 dataPacked11 184 (Count.a2 184) = true := numeric_to_check (Count.a2 184) Numeric.ok_11_184_a2 (by decide +kernel) (by rfl)
private theorem mean11_184_b4 : check data11 dataPacked11 184 (Count.b4 184) = true := numeric_to_check (Count.b4 184) Numeric.ok_11_184_b4 (by decide +kernel) (by rfl)
private theorem mean11_184_b3 : check data11 dataPacked11 184 (Count.b3 184) = true := numeric_to_check (Count.b3 184) Numeric.ok_11_184_b3 (by decide +kernel) (by rfl)
private theorem mean11_184_b2 : check data11 dataPacked11 184 (Count.b2 184) = true := numeric_to_check (Count.b2 184) Numeric.ok_11_184_b2 (by decide +kernel) (by rfl)

private theorem mean11_184 : core data11 dataPacked11 184 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_184_a4 ?_
  refine accept mean11_184_a3 ?_
  refine accept mean11_184_a2 ?_
  refine accept mean11_184_b4 ?_
  refine accept mean11_184_b3 ?_
  refine accept mean11_184_b2 ?_
  simp

private theorem mean11_185_a4 : check data11 dataPacked11 185 (Count.a4 185) = true := numeric_to_check (Count.a4 185) Numeric.ok_11_185_a4 (by decide +kernel) (by rfl)
private theorem mean11_185_a3 : check data11 dataPacked11 185 (Count.a3 185) = true := numeric_to_check (Count.a3 185) Numeric.ok_11_185_a3 (by decide +kernel) (by rfl)
private theorem mean11_185_a2 : check data11 dataPacked11 185 (Count.a2 185) = true := numeric_to_check (Count.a2 185) Numeric.ok_11_185_a2 (by decide +kernel) (by rfl)
private theorem mean11_185_b4 : check data11 dataPacked11 185 (Count.b4 185) = true := numeric_to_check (Count.b4 185) Numeric.ok_11_185_b4 (by decide +kernel) (by rfl)
private theorem mean11_185_b3 : check data11 dataPacked11 185 (Count.b3 185) = true := numeric_to_check (Count.b3 185) Numeric.ok_11_185_b3 (by decide +kernel) (by rfl)
private theorem mean11_185_b2 : check data11 dataPacked11 185 (Count.b2 185) = true := numeric_to_check (Count.b2 185) Numeric.ok_11_185_b2 (by decide +kernel) (by rfl)

private theorem mean11_185 : core data11 dataPacked11 185 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_185_a4 ?_
  refine accept mean11_185_a3 ?_
  refine accept mean11_185_a2 ?_
  refine accept mean11_185_b4 ?_
  refine accept mean11_185_b3 ?_
  refine accept mean11_185_b2 ?_
  simp

private theorem mean11_186_a4 : check data11 dataPacked11 186 (Count.a4 186) = true := numeric_to_check (Count.a4 186) Numeric.ok_11_186_a4 (by decide +kernel) (by rfl)
private theorem mean11_186_a3 : check data11 dataPacked11 186 (Count.a3 186) = true := numeric_to_check (Count.a3 186) Numeric.ok_11_186_a3 (by decide +kernel) (by rfl)
private theorem mean11_186_a2 : check data11 dataPacked11 186 (Count.a2 186) = true := numeric_to_check (Count.a2 186) Numeric.ok_11_186_a2 (by decide +kernel) (by rfl)
private theorem mean11_186_b4 : check data11 dataPacked11 186 (Count.b4 186) = true := numeric_to_check (Count.b4 186) Numeric.ok_11_186_b4 (by decide +kernel) (by rfl)
private theorem mean11_186_b3 : check data11 dataPacked11 186 (Count.b3 186) = true := numeric_to_check (Count.b3 186) Numeric.ok_11_186_b3 (by decide +kernel) (by rfl)
private theorem mean11_186_b2 : check data11 dataPacked11 186 (Count.b2 186) = true := numeric_to_check (Count.b2 186) Numeric.ok_11_186_b2 (by decide +kernel) (by rfl)

private theorem mean11_186 : core data11 dataPacked11 186 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_186_a4 ?_
  refine accept mean11_186_a3 ?_
  refine accept mean11_186_a2 ?_
  refine accept mean11_186_b4 ?_
  refine accept mean11_186_b3 ?_
  refine accept mean11_186_b2 ?_
  simp

private theorem mean11_187_a4 : check data11 dataPacked11 187 (Count.a4 187) = true := numeric_to_check (Count.a4 187) Numeric.ok_11_187_a4 (by decide +kernel) (by rfl)
private theorem mean11_187_a3 : check data11 dataPacked11 187 (Count.a3 187) = true := numeric_to_check (Count.a3 187) Numeric.ok_11_187_a3 (by decide +kernel) (by rfl)
private theorem mean11_187_a2 : check data11 dataPacked11 187 (Count.a2 187) = true := numeric_to_check (Count.a2 187) Numeric.ok_11_187_a2 (by decide +kernel) (by rfl)
private theorem mean11_187_b4 : check data11 dataPacked11 187 (Count.b4 187) = true := numeric_to_check (Count.b4 187) Numeric.ok_11_187_b4 (by decide +kernel) (by rfl)
private theorem mean11_187_b3 : check data11 dataPacked11 187 (Count.b3 187) = true := numeric_to_check (Count.b3 187) Numeric.ok_11_187_b3 (by decide +kernel) (by rfl)
private theorem mean11_187_b2 : check data11 dataPacked11 187 (Count.b2 187) = true := numeric_to_check (Count.b2 187) Numeric.ok_11_187_b2 (by decide +kernel) (by rfl)

private theorem mean11_187 : core data11 dataPacked11 187 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_187_a4 ?_
  refine accept mean11_187_a3 ?_
  refine accept mean11_187_a2 ?_
  refine accept mean11_187_b4 ?_
  refine accept mean11_187_b3 ?_
  refine accept mean11_187_b2 ?_
  simp

private theorem mean11_188_a4 : check data11 dataPacked11 188 (Count.a4 188) = true := numeric_to_check (Count.a4 188) Numeric.ok_11_188_a4 (by decide +kernel) (by rfl)
private theorem mean11_188_a3 : check data11 dataPacked11 188 (Count.a3 188) = true := numeric_to_check (Count.a3 188) Numeric.ok_11_188_a3 (by decide +kernel) (by rfl)
private theorem mean11_188_a2 : check data11 dataPacked11 188 (Count.a2 188) = true := numeric_to_check (Count.a2 188) Numeric.ok_11_188_a2 (by decide +kernel) (by rfl)
private theorem mean11_188_b4 : check data11 dataPacked11 188 (Count.b4 188) = true := numeric_to_check (Count.b4 188) Numeric.ok_11_188_b4 (by decide +kernel) (by rfl)
private theorem mean11_188_b3 : check data11 dataPacked11 188 (Count.b3 188) = true := numeric_to_check (Count.b3 188) Numeric.ok_11_188_b3 (by decide +kernel) (by rfl)
private theorem mean11_188_b2 : check data11 dataPacked11 188 (Count.b2 188) = true := numeric_to_check (Count.b2 188) Numeric.ok_11_188_b2 (by decide +kernel) (by rfl)

private theorem mean11_188 : core data11 dataPacked11 188 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_188_a4 ?_
  refine accept mean11_188_a3 ?_
  refine accept mean11_188_a2 ?_
  refine accept mean11_188_b4 ?_
  refine accept mean11_188_b3 ?_
  refine accept mean11_188_b2 ?_
  simp

private theorem mean11_189_a4 : check data11 dataPacked11 189 (Count.a4 189) = true := numeric_to_check (Count.a4 189) Numeric.ok_11_189_a4 (by decide +kernel) (by rfl)
private theorem mean11_189_a3 : check data11 dataPacked11 189 (Count.a3 189) = true := numeric_to_check (Count.a3 189) Numeric.ok_11_189_a3 (by decide +kernel) (by rfl)
private theorem mean11_189_a2 : check data11 dataPacked11 189 (Count.a2 189) = true := numeric_to_check (Count.a2 189) Numeric.ok_11_189_a2 (by decide +kernel) (by rfl)
private theorem mean11_189_b4 : check data11 dataPacked11 189 (Count.b4 189) = true := numeric_to_check (Count.b4 189) Numeric.ok_11_189_b4 (by decide +kernel) (by rfl)
private theorem mean11_189_b3 : check data11 dataPacked11 189 (Count.b3 189) = true := numeric_to_check (Count.b3 189) Numeric.ok_11_189_b3 (by decide +kernel) (by rfl)
private theorem mean11_189_b2 : check data11 dataPacked11 189 (Count.b2 189) = true := numeric_to_check (Count.b2 189) Numeric.ok_11_189_b2 (by decide +kernel) (by rfl)

private theorem mean11_189 : core data11 dataPacked11 189 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_189_a4 ?_
  refine accept mean11_189_a3 ?_
  refine accept mean11_189_a2 ?_
  refine accept mean11_189_b4 ?_
  refine accept mean11_189_b3 ?_
  refine accept mean11_189_b2 ?_
  simp

private theorem mean11_190_a4 : check data11 dataPacked11 190 (Count.a4 190) = true := numeric_to_check (Count.a4 190) Numeric.ok_11_190_a4 (by decide +kernel) (by rfl)
private theorem mean11_190_a3 : check data11 dataPacked11 190 (Count.a3 190) = true := numeric_to_check (Count.a3 190) Numeric.ok_11_190_a3 (by decide +kernel) (by rfl)
private theorem mean11_190_a2 : check data11 dataPacked11 190 (Count.a2 190) = true := numeric_to_check (Count.a2 190) Numeric.ok_11_190_a2 (by decide +kernel) (by rfl)
private theorem mean11_190_b4 : check data11 dataPacked11 190 (Count.b4 190) = true := numeric_to_check (Count.b4 190) Numeric.ok_11_190_b4 (by decide +kernel) (by rfl)
private theorem mean11_190_b3 : check data11 dataPacked11 190 (Count.b3 190) = true := numeric_to_check (Count.b3 190) Numeric.ok_11_190_b3 (by decide +kernel) (by rfl)
private theorem mean11_190_b2 : check data11 dataPacked11 190 (Count.b2 190) = true := numeric_to_check (Count.b2 190) Numeric.ok_11_190_b2 (by decide +kernel) (by rfl)

private theorem mean11_190 : core data11 dataPacked11 190 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_190_a4 ?_
  refine accept mean11_190_a3 ?_
  refine accept mean11_190_a2 ?_
  refine accept mean11_190_b4 ?_
  refine accept mean11_190_b3 ?_
  refine accept mean11_190_b2 ?_
  simp

private theorem mean11_191_a4 : check data11 dataPacked11 191 (Count.a4 191) = true := numeric_to_check (Count.a4 191) Numeric.ok_11_191_a4 (by decide +kernel) (by rfl)
private theorem mean11_191_a3 : check data11 dataPacked11 191 (Count.a3 191) = true := numeric_to_check (Count.a3 191) Numeric.ok_11_191_a3 (by decide +kernel) (by rfl)
private theorem mean11_191_a2 : check data11 dataPacked11 191 (Count.a2 191) = true := numeric_to_check (Count.a2 191) Numeric.ok_11_191_a2 (by decide +kernel) (by rfl)
private theorem mean11_191_b4 : check data11 dataPacked11 191 (Count.b4 191) = true := numeric_to_check (Count.b4 191) Numeric.ok_11_191_b4 (by decide +kernel) (by rfl)
private theorem mean11_191_b3 : check data11 dataPacked11 191 (Count.b3 191) = true := numeric_to_check (Count.b3 191) Numeric.ok_11_191_b3 (by decide +kernel) (by rfl)
private theorem mean11_191_b2 : check data11 dataPacked11 191 (Count.b2 191) = true := numeric_to_check (Count.b2 191) Numeric.ok_11_191_b2 (by decide +kernel) (by rfl)

private theorem mean11_191 : core data11 dataPacked11 191 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_191_a4 ?_
  refine accept mean11_191_a3 ?_
  refine accept mean11_191_a2 ?_
  refine accept mean11_191_b4 ?_
  refine accept mean11_191_b3 ?_
  refine accept mean11_191_b2 ?_
  simp

theorem spanE11V184 : Segment data11 dataPacked11 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean11_184)
  (single mean11_185))
  (join 186 1 1
  (single mean11_186)
  (single mean11_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean11_188)
  (single mean11_189))
  (join 190 1 1
  (single mean11_190)
  (single mean11_191))))

end Reservations.Exterior.CertKernel.Ultra
