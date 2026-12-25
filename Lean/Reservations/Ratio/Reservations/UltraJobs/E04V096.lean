import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData04

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean04_096_a4 : check data04 dataPacked04 96 (Count.a4 96) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_096_a3 : check data04 dataPacked04 96 (Count.a3 96) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_096_a2 : check data04 dataPacked04 96 (Count.a2 96) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_096_a1 : check data04 dataPacked04 96 (Count.a1 96) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_096 : core data04 dataPacked04 96 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_096_a4 ?_
  refine accept mean04_096_a3 ?_
  refine accept mean04_096_a2 ?_
  refine accept mean04_096_a1 ?_
  simp

private theorem mean04_097_a4 : check data04 dataPacked04 97 (Count.a4 97) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_097_a3 : check data04 dataPacked04 97 (Count.a3 97) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_097_a2 : check data04 dataPacked04 97 (Count.a2 97) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_097_a1 : check data04 dataPacked04 97 (Count.a1 97) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_097 : core data04 dataPacked04 97 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_097_a4 ?_
  refine accept mean04_097_a3 ?_
  refine accept mean04_097_a2 ?_
  refine accept mean04_097_a1 ?_
  simp

private theorem mean04_098_a4 : check data04 dataPacked04 98 (Count.a4 98) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_098_a3 : check data04 dataPacked04 98 (Count.a3 98) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_098_a2 : check data04 dataPacked04 98 (Count.a2 98) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_098_a1 : check data04 dataPacked04 98 (Count.a1 98) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_098 : core data04 dataPacked04 98 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_098_a4 ?_
  refine accept mean04_098_a3 ?_
  refine accept mean04_098_a2 ?_
  refine accept mean04_098_a1 ?_
  simp

private theorem mean04_099_a4 : check data04 dataPacked04 99 (Count.a4 99) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_099_a3 : check data04 dataPacked04 99 (Count.a3 99) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_099_a2 : check data04 dataPacked04 99 (Count.a2 99) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_099_a1 : check data04 dataPacked04 99 (Count.a1 99) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_099 : core data04 dataPacked04 99 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_099_a4 ?_
  refine accept mean04_099_a3 ?_
  refine accept mean04_099_a2 ?_
  refine accept mean04_099_a1 ?_
  simp

private theorem mean04_100_a4 : check data04 dataPacked04 100 (Count.a4 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_100_a3 : check data04 dataPacked04 100 (Count.a3 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_100_a2 : check data04 dataPacked04 100 (Count.a2 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_100_b4 : check data04 dataPacked04 100 (Count.b4 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_100_b3 : check data04 dataPacked04 100 (Count.b3 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_100_b2 : check data04 dataPacked04 100 (Count.b2 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_100 : core data04 dataPacked04 100 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_100_a4 ?_
  refine accept mean04_100_a3 ?_
  refine accept mean04_100_a2 ?_
  refine accept mean04_100_b4 ?_
  refine accept mean04_100_b3 ?_
  refine accept mean04_100_b2 ?_
  simp

private theorem mean04_101_a4 : check data04 dataPacked04 101 (Count.a4 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_101_a3 : check data04 dataPacked04 101 (Count.a3 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_101_a2 : check data04 dataPacked04 101 (Count.a2 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_101_b4 : check data04 dataPacked04 101 (Count.b4 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_101_b3 : check data04 dataPacked04 101 (Count.b3 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_101_b2 : check data04 dataPacked04 101 (Count.b2 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_101 : core data04 dataPacked04 101 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_101_a4 ?_
  refine accept mean04_101_a3 ?_
  refine accept mean04_101_a2 ?_
  refine accept mean04_101_b4 ?_
  refine accept mean04_101_b3 ?_
  refine accept mean04_101_b2 ?_
  simp

private theorem mean04_102_a4 : check data04 dataPacked04 102 (Count.a4 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_102_a3 : check data04 dataPacked04 102 (Count.a3 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_102_a2 : check data04 dataPacked04 102 (Count.a2 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_102_b4 : check data04 dataPacked04 102 (Count.b4 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_102_b3 : check data04 dataPacked04 102 (Count.b3 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_102_b2 : check data04 dataPacked04 102 (Count.b2 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_102 : core data04 dataPacked04 102 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_102_a4 ?_
  refine accept mean04_102_a3 ?_
  refine accept mean04_102_a2 ?_
  refine accept mean04_102_b4 ?_
  refine accept mean04_102_b3 ?_
  refine accept mean04_102_b2 ?_
  simp

private theorem mean04_103_a4 : check data04 dataPacked04 103 (Count.a4 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_103_a3 : check data04 dataPacked04 103 (Count.a3 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_103_a2 : check data04 dataPacked04 103 (Count.a2 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_103_b4 : check data04 dataPacked04 103 (Count.b4 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_103_b3 : check data04 dataPacked04 103 (Count.b3 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_103_b2 : check data04 dataPacked04 103 (Count.b2 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_103 : core data04 dataPacked04 103 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_103_a4 ?_
  refine accept mean04_103_a3 ?_
  refine accept mean04_103_a2 ?_
  refine accept mean04_103_b4 ?_
  refine accept mean04_103_b3 ?_
  refine accept mean04_103_b2 ?_
  simp

theorem spanE04V096 : Segment data04 dataPacked04 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean04_096)
  (single mean04_097))
  (join 98 1 1
  (single mean04_098)
  (single mean04_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean04_100)
  (single mean04_101))
  (join 102 1 1
  (single mean04_102)
  (single mean04_103))))

end Reservations.Exterior.CertKernel.Ultra
