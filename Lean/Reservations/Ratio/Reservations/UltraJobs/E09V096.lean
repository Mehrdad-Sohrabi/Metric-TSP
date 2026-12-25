import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData09

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean09_096_a4 : check data09 dataPacked09 96 (Count.a4 96) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_096_a3 : check data09 dataPacked09 96 (Count.a3 96) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_096_a2 : check data09 dataPacked09 96 (Count.a2 96) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_096_a1 : check data09 dataPacked09 96 (Count.a1 96) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_096 : core data09 dataPacked09 96 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_096_a4 ?_
  refine accept mean09_096_a3 ?_
  refine accept mean09_096_a2 ?_
  refine accept mean09_096_a1 ?_
  simp

private theorem mean09_097_a4 : check data09 dataPacked09 97 (Count.a4 97) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_097_a3 : check data09 dataPacked09 97 (Count.a3 97) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_097_a2 : check data09 dataPacked09 97 (Count.a2 97) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_097_a1 : check data09 dataPacked09 97 (Count.a1 97) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_097 : core data09 dataPacked09 97 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_097_a4 ?_
  refine accept mean09_097_a3 ?_
  refine accept mean09_097_a2 ?_
  refine accept mean09_097_a1 ?_
  simp

private theorem mean09_098_a4 : check data09 dataPacked09 98 (Count.a4 98) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_098_a3 : check data09 dataPacked09 98 (Count.a3 98) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_098_a2 : check data09 dataPacked09 98 (Count.a2 98) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_098_a1 : check data09 dataPacked09 98 (Count.a1 98) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_098 : core data09 dataPacked09 98 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_098_a4 ?_
  refine accept mean09_098_a3 ?_
  refine accept mean09_098_a2 ?_
  refine accept mean09_098_a1 ?_
  simp

private theorem mean09_099_a4 : check data09 dataPacked09 99 (Count.a4 99) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_099_a3 : check data09 dataPacked09 99 (Count.a3 99) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_099_a2 : check data09 dataPacked09 99 (Count.a2 99) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_099_a1 : check data09 dataPacked09 99 (Count.a1 99) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_099 : core data09 dataPacked09 99 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_099_a4 ?_
  refine accept mean09_099_a3 ?_
  refine accept mean09_099_a2 ?_
  refine accept mean09_099_a1 ?_
  simp

private theorem mean09_100_a4 : check data09 dataPacked09 100 (Count.a4 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_100_a3 : check data09 dataPacked09 100 (Count.a3 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_100_a2 : check data09 dataPacked09 100 (Count.a2 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_100_b4 : check data09 dataPacked09 100 (Count.b4 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_100_b3 : check data09 dataPacked09 100 (Count.b3 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_100_b2 : check data09 dataPacked09 100 (Count.b2 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_100 : core data09 dataPacked09 100 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_100_a4 ?_
  refine accept mean09_100_a3 ?_
  refine accept mean09_100_a2 ?_
  refine accept mean09_100_b4 ?_
  refine accept mean09_100_b3 ?_
  refine accept mean09_100_b2 ?_
  simp

private theorem mean09_101_a4 : check data09 dataPacked09 101 (Count.a4 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_101_a3 : check data09 dataPacked09 101 (Count.a3 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_101_a2 : check data09 dataPacked09 101 (Count.a2 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_101_b4 : check data09 dataPacked09 101 (Count.b4 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_101_b3 : check data09 dataPacked09 101 (Count.b3 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_101_b2 : check data09 dataPacked09 101 (Count.b2 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_101 : core data09 dataPacked09 101 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_101_a4 ?_
  refine accept mean09_101_a3 ?_
  refine accept mean09_101_a2 ?_
  refine accept mean09_101_b4 ?_
  refine accept mean09_101_b3 ?_
  refine accept mean09_101_b2 ?_
  simp

private theorem mean09_102_a4 : check data09 dataPacked09 102 (Count.a4 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_102_a3 : check data09 dataPacked09 102 (Count.a3 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_102_a2 : check data09 dataPacked09 102 (Count.a2 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_102_b4 : check data09 dataPacked09 102 (Count.b4 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_102_b3 : check data09 dataPacked09 102 (Count.b3 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_102_b2 : check data09 dataPacked09 102 (Count.b2 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_102 : core data09 dataPacked09 102 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_102_a4 ?_
  refine accept mean09_102_a3 ?_
  refine accept mean09_102_a2 ?_
  refine accept mean09_102_b4 ?_
  refine accept mean09_102_b3 ?_
  refine accept mean09_102_b2 ?_
  simp

private theorem mean09_103_a4 : check data09 dataPacked09 103 (Count.a4 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_103_a3 : check data09 dataPacked09 103 (Count.a3 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_103_a2 : check data09 dataPacked09 103 (Count.a2 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_103_b4 : check data09 dataPacked09 103 (Count.b4 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_103_b3 : check data09 dataPacked09 103 (Count.b3 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_103_b2 : check data09 dataPacked09 103 (Count.b2 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_103 : core data09 dataPacked09 103 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_103_a4 ?_
  refine accept mean09_103_a3 ?_
  refine accept mean09_103_a2 ?_
  refine accept mean09_103_b4 ?_
  refine accept mean09_103_b3 ?_
  refine accept mean09_103_b2 ?_
  simp

theorem spanE09V096 : Segment data09 dataPacked09 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean09_096)
  (single mean09_097))
  (join 98 1 1
  (single mean09_098)
  (single mean09_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean09_100)
  (single mean09_101))
  (join 102 1 1
  (single mean09_102)
  (single mean09_103))))

end Reservations.Exterior.CertKernel.Ultra
