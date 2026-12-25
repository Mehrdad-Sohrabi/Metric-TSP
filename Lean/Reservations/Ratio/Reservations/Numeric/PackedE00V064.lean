import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_064_a4 :
    check data00 dataPacked00 64 (Count.a4 64) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_064_a3 :
    check data00 dataPacked00 64 (Count.a3 64) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_064_a2 :
    check data00 dataPacked00 64 (Count.a2 64) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_064_a1 :
    check data00 dataPacked00 64 (Count.a1 64) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_064 : Retained data00 dataPacked00 false 64 := by
  refine accept mean00_064_a4 ?_
  refine accept mean00_064_a3 ?_
  refine accept mean00_064_a2 ?_
  refine accept mean00_064_a1 ?_
  simp

private theorem mean00_065_a4 :
    check data00 dataPacked00 65 (Count.a4 65) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_065_a3 :
    check data00 dataPacked00 65 (Count.a3 65) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_065_a2 :
    check data00 dataPacked00 65 (Count.a2 65) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_065_a1 :
    check data00 dataPacked00 65 (Count.a1 65) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_065 : Retained data00 dataPacked00 false 65 := by
  refine accept mean00_065_a4 ?_
  refine accept mean00_065_a3 ?_
  refine accept mean00_065_a2 ?_
  refine accept mean00_065_a1 ?_
  simp

private theorem mean00_066_a4 :
    check data00 dataPacked00 66 (Count.a4 66) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_066_a3 :
    check data00 dataPacked00 66 (Count.a3 66) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_066_a2 :
    check data00 dataPacked00 66 (Count.a2 66) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_066_a1 :
    check data00 dataPacked00 66 (Count.a1 66) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_066 : Retained data00 dataPacked00 false 66 := by
  refine accept mean00_066_a4 ?_
  refine accept mean00_066_a3 ?_
  refine accept mean00_066_a2 ?_
  refine accept mean00_066_a1 ?_
  simp

private theorem mean00_067_a4 :
    check data00 dataPacked00 67 (Count.a4 67) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_067_a3 :
    check data00 dataPacked00 67 (Count.a3 67) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_067_a2 :
    check data00 dataPacked00 67 (Count.a2 67) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_067_a1 :
    check data00 dataPacked00 67 (Count.a1 67) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_067 : Retained data00 dataPacked00 false 67 := by
  refine accept mean00_067_a4 ?_
  refine accept mean00_067_a3 ?_
  refine accept mean00_067_a2 ?_
  refine accept mean00_067_a1 ?_
  simp

private theorem mean00_068_a4 :
    check data00 dataPacked00 68 (Count.a4 68) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_068_a3 :
    check data00 dataPacked00 68 (Count.a3 68) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_068_a2 :
    check data00 dataPacked00 68 (Count.a2 68) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_068_a1 :
    check data00 dataPacked00 68 (Count.a1 68) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_068 : Retained data00 dataPacked00 false 68 := by
  refine accept mean00_068_a4 ?_
  refine accept mean00_068_a3 ?_
  refine accept mean00_068_a2 ?_
  refine accept mean00_068_a1 ?_
  simp

private theorem mean00_069_a4 :
    check data00 dataPacked00 69 (Count.a4 69) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_069_a3 :
    check data00 dataPacked00 69 (Count.a3 69) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_069_a2 :
    check data00 dataPacked00 69 (Count.a2 69) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_069_a1 :
    check data00 dataPacked00 69 (Count.a1 69) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_069 : Retained data00 dataPacked00 false 69 := by
  refine accept mean00_069_a4 ?_
  refine accept mean00_069_a3 ?_
  refine accept mean00_069_a2 ?_
  refine accept mean00_069_a1 ?_
  simp

private theorem mean00_070_a4 :
    check data00 dataPacked00 70 (Count.a4 70) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_070_a3 :
    check data00 dataPacked00 70 (Count.a3 70) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_070_a2 :
    check data00 dataPacked00 70 (Count.a2 70) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_070_a1 :
    check data00 dataPacked00 70 (Count.a1 70) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_070 : Retained data00 dataPacked00 false 70 := by
  refine accept mean00_070_a4 ?_
  refine accept mean00_070_a3 ?_
  refine accept mean00_070_a2 ?_
  refine accept mean00_070_a1 ?_
  simp

private theorem mean00_071_a4 :
    check data00 dataPacked00 71 (Count.a4 71) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_071_a3 :
    check data00 dataPacked00 71 (Count.a3 71) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_071_a2 :
    check data00 dataPacked00 71 (Count.a2 71) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_071_a1 :
    check data00 dataPacked00 71 (Count.a1 71) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_071 : Retained data00 dataPacked00 false 71 := by
  refine accept mean00_071_a4 ?_
  refine accept mean00_071_a3 ?_
  refine accept mean00_071_a2 ?_
  refine accept mean00_071_a1 ?_
  simp

theorem coveredE00V064 : RetainedSegment data00 dataPacked00 false 64 8 :=
  (RetainedSegment.join 64 4 4
    (RetainedSegment.join 64 2 2
    (RetainedSegment.join 64 1 1
    (RetainedSegment.single mean00_064)
    (RetainedSegment.single mean00_065))
    (RetainedSegment.join 66 1 1
    (RetainedSegment.single mean00_066)
    (RetainedSegment.single mean00_067)))
    (RetainedSegment.join 68 2 2
    (RetainedSegment.join 68 1 1
    (RetainedSegment.single mean00_068)
    (RetainedSegment.single mean00_069))
    (RetainedSegment.join 70 1 1
    (RetainedSegment.single mean00_070)
    (RetainedSegment.single mean00_071))))

theorem spanE00V064 : Segment data00 dataPacked00 64 8 :=
  coveredE00V064.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V064
