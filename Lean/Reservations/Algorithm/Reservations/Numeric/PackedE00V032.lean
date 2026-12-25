import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_032_a4 :
    check data00 dataPacked00 32 (Count.a4 32) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_032_a3 :
    check data00 dataPacked00 32 (Count.a3 32) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_032_a2 :
    check data00 dataPacked00 32 (Count.a2 32) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_032_a1 :
    check data00 dataPacked00 32 (Count.a1 32) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_032 : Retained data00 dataPacked00 false 32 := by
  refine accept mean00_032_a4 ?_
  refine accept mean00_032_a3 ?_
  refine accept mean00_032_a2 ?_
  refine accept mean00_032_a1 ?_
  simp

private theorem mean00_033_a4 :
    check data00 dataPacked00 33 (Count.a4 33) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_033_a3 :
    check data00 dataPacked00 33 (Count.a3 33) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_033_a2 :
    check data00 dataPacked00 33 (Count.a2 33) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_033_a1 :
    check data00 dataPacked00 33 (Count.a1 33) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_033 : Retained data00 dataPacked00 false 33 := by
  refine accept mean00_033_a4 ?_
  refine accept mean00_033_a3 ?_
  refine accept mean00_033_a2 ?_
  refine accept mean00_033_a1 ?_
  simp

private theorem mean00_034_a4 :
    check data00 dataPacked00 34 (Count.a4 34) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_034_a3 :
    check data00 dataPacked00 34 (Count.a3 34) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_034_a2 :
    check data00 dataPacked00 34 (Count.a2 34) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_034_a1 :
    check data00 dataPacked00 34 (Count.a1 34) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_034 : Retained data00 dataPacked00 false 34 := by
  refine accept mean00_034_a4 ?_
  refine accept mean00_034_a3 ?_
  refine accept mean00_034_a2 ?_
  refine accept mean00_034_a1 ?_
  simp

private theorem mean00_035_a4 :
    check data00 dataPacked00 35 (Count.a4 35) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_035_a3 :
    check data00 dataPacked00 35 (Count.a3 35) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_035_a2 :
    check data00 dataPacked00 35 (Count.a2 35) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_035_a1 :
    check data00 dataPacked00 35 (Count.a1 35) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_035 : Retained data00 dataPacked00 false 35 := by
  refine accept mean00_035_a4 ?_
  refine accept mean00_035_a3 ?_
  refine accept mean00_035_a2 ?_
  refine accept mean00_035_a1 ?_
  simp

private theorem mean00_036_a4 :
    check data00 dataPacked00 36 (Count.a4 36) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_036_a3 :
    check data00 dataPacked00 36 (Count.a3 36) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_036_a2 :
    check data00 dataPacked00 36 (Count.a2 36) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_036_a1 :
    check data00 dataPacked00 36 (Count.a1 36) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_036 : Retained data00 dataPacked00 false 36 := by
  refine accept mean00_036_a4 ?_
  refine accept mean00_036_a3 ?_
  refine accept mean00_036_a2 ?_
  refine accept mean00_036_a1 ?_
  simp

private theorem mean00_037_a4 :
    check data00 dataPacked00 37 (Count.a4 37) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_037_a3 :
    check data00 dataPacked00 37 (Count.a3 37) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_037_a2 :
    check data00 dataPacked00 37 (Count.a2 37) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_037_a1 :
    check data00 dataPacked00 37 (Count.a1 37) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_037 : Retained data00 dataPacked00 false 37 := by
  refine accept mean00_037_a4 ?_
  refine accept mean00_037_a3 ?_
  refine accept mean00_037_a2 ?_
  refine accept mean00_037_a1 ?_
  simp

private theorem mean00_038_a4 :
    check data00 dataPacked00 38 (Count.a4 38) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_038_a3 :
    check data00 dataPacked00 38 (Count.a3 38) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_038_a2 :
    check data00 dataPacked00 38 (Count.a2 38) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_038_a1 :
    check data00 dataPacked00 38 (Count.a1 38) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_038 : Retained data00 dataPacked00 false 38 := by
  refine accept mean00_038_a4 ?_
  refine accept mean00_038_a3 ?_
  refine accept mean00_038_a2 ?_
  refine accept mean00_038_a1 ?_
  simp

private theorem mean00_039_a4 :
    check data00 dataPacked00 39 (Count.a4 39) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_039_a3 :
    check data00 dataPacked00 39 (Count.a3 39) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_039_a2 :
    check data00 dataPacked00 39 (Count.a2 39) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_039_a1 :
    check data00 dataPacked00 39 (Count.a1 39) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_039 : Retained data00 dataPacked00 false 39 := by
  refine accept mean00_039_a4 ?_
  refine accept mean00_039_a3 ?_
  refine accept mean00_039_a2 ?_
  refine accept mean00_039_a1 ?_
  simp

theorem coveredE00V032 : RetainedSegment data00 dataPacked00 false 32 8 :=
  (RetainedSegment.join 32 4 4
    (RetainedSegment.join 32 2 2
    (RetainedSegment.join 32 1 1
    (RetainedSegment.single mean00_032)
    (RetainedSegment.single mean00_033))
    (RetainedSegment.join 34 1 1
    (RetainedSegment.single mean00_034)
    (RetainedSegment.single mean00_035)))
    (RetainedSegment.join 36 2 2
    (RetainedSegment.join 36 1 1
    (RetainedSegment.single mean00_036)
    (RetainedSegment.single mean00_037))
    (RetainedSegment.join 38 1 1
    (RetainedSegment.single mean00_038)
    (RetainedSegment.single mean00_039))))

theorem spanE00V032 : Segment data00 dataPacked00 32 8 :=
  coveredE00V032.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V032
