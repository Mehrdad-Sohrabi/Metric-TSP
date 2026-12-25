import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_080_a4 :
    check data00 dataPacked00 80 (Count.a4 80) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_080_a3 :
    check data00 dataPacked00 80 (Count.a3 80) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_080_a2 :
    check data00 dataPacked00 80 (Count.a2 80) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_080_a1 :
    check data00 dataPacked00 80 (Count.a1 80) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_080 : Retained data00 dataPacked00 false 80 := by
  refine accept mean00_080_a4 ?_
  refine accept mean00_080_a3 ?_
  refine accept mean00_080_a2 ?_
  refine accept mean00_080_a1 ?_
  simp

private theorem mean00_081_a4 :
    check data00 dataPacked00 81 (Count.a4 81) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_081_a3 :
    check data00 dataPacked00 81 (Count.a3 81) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_081_a2 :
    check data00 dataPacked00 81 (Count.a2 81) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_081_a1 :
    check data00 dataPacked00 81 (Count.a1 81) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_081 : Retained data00 dataPacked00 false 81 := by
  refine accept mean00_081_a4 ?_
  refine accept mean00_081_a3 ?_
  refine accept mean00_081_a2 ?_
  refine accept mean00_081_a1 ?_
  simp

private theorem mean00_082_a4 :
    check data00 dataPacked00 82 (Count.a4 82) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_082_a3 :
    check data00 dataPacked00 82 (Count.a3 82) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_082_a2 :
    check data00 dataPacked00 82 (Count.a2 82) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_082_a1 :
    check data00 dataPacked00 82 (Count.a1 82) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_082 : Retained data00 dataPacked00 false 82 := by
  refine accept mean00_082_a4 ?_
  refine accept mean00_082_a3 ?_
  refine accept mean00_082_a2 ?_
  refine accept mean00_082_a1 ?_
  simp

private theorem mean00_083_a4 :
    check data00 dataPacked00 83 (Count.a4 83) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_083_a3 :
    check data00 dataPacked00 83 (Count.a3 83) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_083_a2 :
    check data00 dataPacked00 83 (Count.a2 83) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_083_a1 :
    check data00 dataPacked00 83 (Count.a1 83) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_083 : Retained data00 dataPacked00 false 83 := by
  refine accept mean00_083_a4 ?_
  refine accept mean00_083_a3 ?_
  refine accept mean00_083_a2 ?_
  refine accept mean00_083_a1 ?_
  simp

private theorem mean00_084_a4 :
    check data00 dataPacked00 84 (Count.a4 84) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_084_a3 :
    check data00 dataPacked00 84 (Count.a3 84) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_084_a2 :
    check data00 dataPacked00 84 (Count.a2 84) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_084_a1 :
    check data00 dataPacked00 84 (Count.a1 84) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_084 : Retained data00 dataPacked00 false 84 := by
  refine accept mean00_084_a4 ?_
  refine accept mean00_084_a3 ?_
  refine accept mean00_084_a2 ?_
  refine accept mean00_084_a1 ?_
  simp

private theorem mean00_085_a4 :
    check data00 dataPacked00 85 (Count.a4 85) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_085_a3 :
    check data00 dataPacked00 85 (Count.a3 85) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_085_a2 :
    check data00 dataPacked00 85 (Count.a2 85) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_085_a1 :
    check data00 dataPacked00 85 (Count.a1 85) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_085 : Retained data00 dataPacked00 false 85 := by
  refine accept mean00_085_a4 ?_
  refine accept mean00_085_a3 ?_
  refine accept mean00_085_a2 ?_
  refine accept mean00_085_a1 ?_
  simp

private theorem mean00_086_a4 :
    check data00 dataPacked00 86 (Count.a4 86) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_086_a3 :
    check data00 dataPacked00 86 (Count.a3 86) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_086_a2 :
    check data00 dataPacked00 86 (Count.a2 86) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_086_a1 :
    check data00 dataPacked00 86 (Count.a1 86) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_086 : Retained data00 dataPacked00 false 86 := by
  refine accept mean00_086_a4 ?_
  refine accept mean00_086_a3 ?_
  refine accept mean00_086_a2 ?_
  refine accept mean00_086_a1 ?_
  simp

private theorem mean00_087_a4 :
    check data00 dataPacked00 87 (Count.a4 87) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_087_a3 :
    check data00 dataPacked00 87 (Count.a3 87) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_087_a2 :
    check data00 dataPacked00 87 (Count.a2 87) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_087_a1 :
    check data00 dataPacked00 87 (Count.a1 87) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_087 : Retained data00 dataPacked00 false 87 := by
  refine accept mean00_087_a4 ?_
  refine accept mean00_087_a3 ?_
  refine accept mean00_087_a2 ?_
  refine accept mean00_087_a1 ?_
  simp

theorem coveredE00V080 : RetainedSegment data00 dataPacked00 false 80 8 :=
  (RetainedSegment.join 80 4 4
    (RetainedSegment.join 80 2 2
    (RetainedSegment.join 80 1 1
    (RetainedSegment.single mean00_080)
    (RetainedSegment.single mean00_081))
    (RetainedSegment.join 82 1 1
    (RetainedSegment.single mean00_082)
    (RetainedSegment.single mean00_083)))
    (RetainedSegment.join 84 2 2
    (RetainedSegment.join 84 1 1
    (RetainedSegment.single mean00_084)
    (RetainedSegment.single mean00_085))
    (RetainedSegment.join 86 1 1
    (RetainedSegment.single mean00_086)
    (RetainedSegment.single mean00_087))))

theorem spanE00V080 : Segment data00 dataPacked00 80 8 :=
  coveredE00V080.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V080
