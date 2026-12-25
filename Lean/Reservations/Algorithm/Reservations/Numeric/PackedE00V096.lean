import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_096_a4 :
    check data00 dataPacked00 96 (Count.a4 96) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_096_a3 :
    check data00 dataPacked00 96 (Count.a3 96) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_096_a2 :
    check data00 dataPacked00 96 (Count.a2 96) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_096_a1 :
    check data00 dataPacked00 96 (Count.a1 96) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_096 : Retained data00 dataPacked00 false 96 := by
  refine accept mean00_096_a4 ?_
  refine accept mean00_096_a3 ?_
  refine accept mean00_096_a2 ?_
  refine accept mean00_096_a1 ?_
  simp

private theorem mean00_097_a4 :
    check data00 dataPacked00 97 (Count.a4 97) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_097_a3 :
    check data00 dataPacked00 97 (Count.a3 97) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_097_a2 :
    check data00 dataPacked00 97 (Count.a2 97) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_097_a1 :
    check data00 dataPacked00 97 (Count.a1 97) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_097 : Retained data00 dataPacked00 false 97 := by
  refine accept mean00_097_a4 ?_
  refine accept mean00_097_a3 ?_
  refine accept mean00_097_a2 ?_
  refine accept mean00_097_a1 ?_
  simp

private theorem mean00_098_a4 :
    check data00 dataPacked00 98 (Count.a4 98) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_098_a3 :
    check data00 dataPacked00 98 (Count.a3 98) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_098_a2 :
    check data00 dataPacked00 98 (Count.a2 98) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_098_a1 :
    check data00 dataPacked00 98 (Count.a1 98) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_098 : Retained data00 dataPacked00 false 98 := by
  refine accept mean00_098_a4 ?_
  refine accept mean00_098_a3 ?_
  refine accept mean00_098_a2 ?_
  refine accept mean00_098_a1 ?_
  simp

private theorem mean00_099_a4 :
    check data00 dataPacked00 99 (Count.a4 99) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_099_a3 :
    check data00 dataPacked00 99 (Count.a3 99) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_099_a2 :
    check data00 dataPacked00 99 (Count.a2 99) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_099_a1 :
    check data00 dataPacked00 99 (Count.a1 99) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_099 : Retained data00 dataPacked00 false 99 := by
  refine accept mean00_099_a4 ?_
  refine accept mean00_099_a3 ?_
  refine accept mean00_099_a2 ?_
  refine accept mean00_099_a1 ?_
  simp

private theorem mean00_100_a4 :
    check data00 dataPacked00 100 (Count.a4 100) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_100_a3 :
    check data00 dataPacked00 100 (Count.a3 100) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_100_a2 :
    check data00 dataPacked00 100 (Count.a2 100) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_100_b4 :
    check data00 dataPacked00 100 (Count.b4 100) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_100_b3 :
    check data00 dataPacked00 100 (Count.b3 100) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_100_b2 :
    check data00 dataPacked00 100 (Count.b2 100) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_100 : Retained data00 dataPacked00 false 100 := by
  refine accept mean00_100_a4 ?_
  refine accept mean00_100_a3 ?_
  refine accept mean00_100_a2 ?_
  refine accept mean00_100_b4 ?_
  refine accept mean00_100_b3 ?_
  refine accept mean00_100_b2 ?_
  simp

private theorem mean00_101_a4 :
    check data00 dataPacked00 101 (Count.a4 101) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_101_a3 :
    check data00 dataPacked00 101 (Count.a3 101) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_101_a2 :
    check data00 dataPacked00 101 (Count.a2 101) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_101_b4 :
    check data00 dataPacked00 101 (Count.b4 101) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_101_b3 :
    check data00 dataPacked00 101 (Count.b3 101) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_101_b2 :
    check data00 dataPacked00 101 (Count.b2 101) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_101 : Retained data00 dataPacked00 false 101 := by
  refine accept mean00_101_a4 ?_
  refine accept mean00_101_a3 ?_
  refine accept mean00_101_a2 ?_
  refine accept mean00_101_b4 ?_
  refine accept mean00_101_b3 ?_
  refine accept mean00_101_b2 ?_
  simp

private theorem mean00_102_a4 :
    check data00 dataPacked00 102 (Count.a4 102) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_102_a3 :
    check data00 dataPacked00 102 (Count.a3 102) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_102_a2 :
    check data00 dataPacked00 102 (Count.a2 102) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_102_b4 :
    check data00 dataPacked00 102 (Count.b4 102) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_102_b3 :
    check data00 dataPacked00 102 (Count.b3 102) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_102_b2 :
    check data00 dataPacked00 102 (Count.b2 102) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_102 : Retained data00 dataPacked00 false 102 := by
  refine accept mean00_102_a4 ?_
  refine accept mean00_102_a3 ?_
  refine accept mean00_102_a2 ?_
  refine accept mean00_102_b4 ?_
  refine accept mean00_102_b3 ?_
  refine accept mean00_102_b2 ?_
  simp

private theorem mean00_103_a4 :
    check data00 dataPacked00 103 (Count.a4 103) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_103_a3 :
    check data00 dataPacked00 103 (Count.a3 103) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_103_a2 :
    check data00 dataPacked00 103 (Count.a2 103) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_103_b4 :
    check data00 dataPacked00 103 (Count.b4 103) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_103_b3 :
    check data00 dataPacked00 103 (Count.b3 103) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_103_b2 :
    check data00 dataPacked00 103 (Count.b2 103) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_103 : Retained data00 dataPacked00 false 103 := by
  refine accept mean00_103_a4 ?_
  refine accept mean00_103_a3 ?_
  refine accept mean00_103_a2 ?_
  refine accept mean00_103_b4 ?_
  refine accept mean00_103_b3 ?_
  refine accept mean00_103_b2 ?_
  simp

theorem coveredE00V096 : RetainedSegment data00 dataPacked00 false 96 8 :=
  (RetainedSegment.join 96 4 4
    (RetainedSegment.join 96 2 2
    (RetainedSegment.join 96 1 1
    (RetainedSegment.single mean00_096)
    (RetainedSegment.single mean00_097))
    (RetainedSegment.join 98 1 1
    (RetainedSegment.single mean00_098)
    (RetainedSegment.single mean00_099)))
    (RetainedSegment.join 100 2 2
    (RetainedSegment.join 100 1 1
    (RetainedSegment.single mean00_100)
    (RetainedSegment.single mean00_101))
    (RetainedSegment.join 102 1 1
    (RetainedSegment.single mean00_102)
    (RetainedSegment.single mean00_103))))

theorem spanE00V096 : Segment data00 dataPacked00 96 8 :=
  coveredE00V096.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V096
