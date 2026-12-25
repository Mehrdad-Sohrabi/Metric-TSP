import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData12

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean12_096_a4 : check data12 dataPacked12 96 (Count.a4 96) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_096_a3 : check data12 dataPacked12 96 (Count.a3 96) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_096_a2 : check data12 dataPacked12 96 (Count.a2 96) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_096_a1 : check data12 dataPacked12 96 (Count.a1 96) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_096 : core data12 dataPacked12 96 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_096_a4 ?_
  refine accept mean12_096_a3 ?_
  refine accept mean12_096_a2 ?_
  refine accept mean12_096_a1 ?_
  simp

private theorem mean12_097_a4 : check data12 dataPacked12 97 (Count.a4 97) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_097_a3 : check data12 dataPacked12 97 (Count.a3 97) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_097_a2 : check data12 dataPacked12 97 (Count.a2 97) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_097_a1 : check data12 dataPacked12 97 (Count.a1 97) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_097 : core data12 dataPacked12 97 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_097_a4 ?_
  refine accept mean12_097_a3 ?_
  refine accept mean12_097_a2 ?_
  refine accept mean12_097_a1 ?_
  simp

private theorem mean12_098_a4 : check data12 dataPacked12 98 (Count.a4 98) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_098_a3 : check data12 dataPacked12 98 (Count.a3 98) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_098_a2 : check data12 dataPacked12 98 (Count.a2 98) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_098_a1 : check data12 dataPacked12 98 (Count.a1 98) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_098 : core data12 dataPacked12 98 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_098_a4 ?_
  refine accept mean12_098_a3 ?_
  refine accept mean12_098_a2 ?_
  refine accept mean12_098_a1 ?_
  simp

private theorem mean12_099_a4 : check data12 dataPacked12 99 (Count.a4 99) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_099_a3 : check data12 dataPacked12 99 (Count.a3 99) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_099_a2 : check data12 dataPacked12 99 (Count.a2 99) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_099_a1 : check data12 dataPacked12 99 (Count.a1 99) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_099 : core data12 dataPacked12 99 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_099_a4 ?_
  refine accept mean12_099_a3 ?_
  refine accept mean12_099_a2 ?_
  refine accept mean12_099_a1 ?_
  simp

private theorem mean12_100_a4 : check data12 dataPacked12 100 (Count.a4 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_100_a3 : check data12 dataPacked12 100 (Count.a3 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_100_a2 : check data12 dataPacked12 100 (Count.a2 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_100_b4 : check data12 dataPacked12 100 (Count.b4 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_100_b3 : check data12 dataPacked12 100 (Count.b3 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_100_b2 : check data12 dataPacked12 100 (Count.b2 100) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_100 : core data12 dataPacked12 100 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_100_a4 ?_
  refine accept mean12_100_a3 ?_
  refine accept mean12_100_a2 ?_
  refine accept mean12_100_b4 ?_
  refine accept mean12_100_b3 ?_
  refine accept mean12_100_b2 ?_
  simp

private theorem mean12_101_a4 : check data12 dataPacked12 101 (Count.a4 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_101_a3 : check data12 dataPacked12 101 (Count.a3 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_101_a2 : check data12 dataPacked12 101 (Count.a2 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_101_b4 : check data12 dataPacked12 101 (Count.b4 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_101_b3 : check data12 dataPacked12 101 (Count.b3 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_101_b2 : check data12 dataPacked12 101 (Count.b2 101) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_101 : core data12 dataPacked12 101 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_101_a4 ?_
  refine accept mean12_101_a3 ?_
  refine accept mean12_101_a2 ?_
  refine accept mean12_101_b4 ?_
  refine accept mean12_101_b3 ?_
  refine accept mean12_101_b2 ?_
  simp

private theorem mean12_102_a4 : check data12 dataPacked12 102 (Count.a4 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_102_a3 : check data12 dataPacked12 102 (Count.a3 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_102_a2 : check data12 dataPacked12 102 (Count.a2 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_102_b4 : check data12 dataPacked12 102 (Count.b4 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_102_b3 : check data12 dataPacked12 102 (Count.b3 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_102_b2 : check data12 dataPacked12 102 (Count.b2 102) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_102 : core data12 dataPacked12 102 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_102_a4 ?_
  refine accept mean12_102_a3 ?_
  refine accept mean12_102_a2 ?_
  refine accept mean12_102_b4 ?_
  refine accept mean12_102_b3 ?_
  refine accept mean12_102_b2 ?_
  simp

private theorem mean12_103_a4 : check data12 dataPacked12 103 (Count.a4 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_103_a3 : check data12 dataPacked12 103 (Count.a3 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_103_a2 : check data12 dataPacked12 103 (Count.a2 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_103_b4 : check data12 dataPacked12 103 (Count.b4 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_103_b3 : check data12 dataPacked12 103 (Count.b3 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_103_b2 : check data12 dataPacked12 103 (Count.b2 103) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_103 : core data12 dataPacked12 103 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_103_a4 ?_
  refine accept mean12_103_a3 ?_
  refine accept mean12_103_a2 ?_
  refine accept mean12_103_b4 ?_
  refine accept mean12_103_b3 ?_
  refine accept mean12_103_b2 ?_
  simp

theorem spanE12V096 : Segment data12 dataPacked12 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean12_096)
  (single mean12_097))
  (join 98 1 1
  (single mean12_098)
  (single mean12_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean12_100)
  (single mean12_101))
  (join 102 1 1
  (single mean12_102)
  (single mean12_103))))

end Reservations.Exterior.CertKernel.Ultra
