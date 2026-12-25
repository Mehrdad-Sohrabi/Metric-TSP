import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_056_a4 :
    check data00 dataPacked00 56 (Count.a4 56) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_056_a3 :
    check data00 dataPacked00 56 (Count.a3 56) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_056_a2 :
    check data00 dataPacked00 56 (Count.a2 56) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_056_a1 :
    check data00 dataPacked00 56 (Count.a1 56) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_056 : Retained data00 dataPacked00 false 56 := by
  refine accept mean00_056_a4 ?_
  refine accept mean00_056_a3 ?_
  refine accept mean00_056_a2 ?_
  refine accept mean00_056_a1 ?_
  simp

private theorem mean00_057_a4 :
    check data00 dataPacked00 57 (Count.a4 57) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_057_a3 :
    check data00 dataPacked00 57 (Count.a3 57) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_057_a2 :
    check data00 dataPacked00 57 (Count.a2 57) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_057_a1 :
    check data00 dataPacked00 57 (Count.a1 57) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_057 : Retained data00 dataPacked00 false 57 := by
  refine accept mean00_057_a4 ?_
  refine accept mean00_057_a3 ?_
  refine accept mean00_057_a2 ?_
  refine accept mean00_057_a1 ?_
  simp

private theorem mean00_058_a4 :
    check data00 dataPacked00 58 (Count.a4 58) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_058_a3 :
    check data00 dataPacked00 58 (Count.a3 58) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_058_a2 :
    check data00 dataPacked00 58 (Count.a2 58) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_058_a1 :
    check data00 dataPacked00 58 (Count.a1 58) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_058 : Retained data00 dataPacked00 false 58 := by
  refine accept mean00_058_a4 ?_
  refine accept mean00_058_a3 ?_
  refine accept mean00_058_a2 ?_
  refine accept mean00_058_a1 ?_
  simp

private theorem mean00_059_a4 :
    check data00 dataPacked00 59 (Count.a4 59) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_059_a3 :
    check data00 dataPacked00 59 (Count.a3 59) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_059_a2 :
    check data00 dataPacked00 59 (Count.a2 59) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_059_a1 :
    check data00 dataPacked00 59 (Count.a1 59) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_059 : Retained data00 dataPacked00 false 59 := by
  refine accept mean00_059_a4 ?_
  refine accept mean00_059_a3 ?_
  refine accept mean00_059_a2 ?_
  refine accept mean00_059_a1 ?_
  simp

private theorem mean00_060_a4 :
    check data00 dataPacked00 60 (Count.a4 60) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_060_a3 :
    check data00 dataPacked00 60 (Count.a3 60) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_060_a2 :
    check data00 dataPacked00 60 (Count.a2 60) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_060_a1 :
    check data00 dataPacked00 60 (Count.a1 60) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_060 : Retained data00 dataPacked00 false 60 := by
  refine accept mean00_060_a4 ?_
  refine accept mean00_060_a3 ?_
  refine accept mean00_060_a2 ?_
  refine accept mean00_060_a1 ?_
  simp

private theorem mean00_061_a4 :
    check data00 dataPacked00 61 (Count.a4 61) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_061_a3 :
    check data00 dataPacked00 61 (Count.a3 61) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_061_a2 :
    check data00 dataPacked00 61 (Count.a2 61) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_061_a1 :
    check data00 dataPacked00 61 (Count.a1 61) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_061 : Retained data00 dataPacked00 false 61 := by
  refine accept mean00_061_a4 ?_
  refine accept mean00_061_a3 ?_
  refine accept mean00_061_a2 ?_
  refine accept mean00_061_a1 ?_
  simp

private theorem mean00_062_a4 :
    check data00 dataPacked00 62 (Count.a4 62) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_062_a3 :
    check data00 dataPacked00 62 (Count.a3 62) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_062_a2 :
    check data00 dataPacked00 62 (Count.a2 62) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_062_a1 :
    check data00 dataPacked00 62 (Count.a1 62) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_062 : Retained data00 dataPacked00 false 62 := by
  refine accept mean00_062_a4 ?_
  refine accept mean00_062_a3 ?_
  refine accept mean00_062_a2 ?_
  refine accept mean00_062_a1 ?_
  simp

private theorem mean00_063_a4 :
    check data00 dataPacked00 63 (Count.a4 63) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_063_a3 :
    check data00 dataPacked00 63 (Count.a3 63) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_063_a2 :
    check data00 dataPacked00 63 (Count.a2 63) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_063_a1 :
    check data00 dataPacked00 63 (Count.a1 63) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_063 : Retained data00 dataPacked00 false 63 := by
  refine accept mean00_063_a4 ?_
  refine accept mean00_063_a3 ?_
  refine accept mean00_063_a2 ?_
  refine accept mean00_063_a1 ?_
  simp

theorem coveredE00V056 : RetainedSegment data00 dataPacked00 false 56 8 :=
  (RetainedSegment.join 56 4 4
    (RetainedSegment.join 56 2 2
    (RetainedSegment.join 56 1 1
    (RetainedSegment.single mean00_056)
    (RetainedSegment.single mean00_057))
    (RetainedSegment.join 58 1 1
    (RetainedSegment.single mean00_058)
    (RetainedSegment.single mean00_059)))
    (RetainedSegment.join 60 2 2
    (RetainedSegment.join 60 1 1
    (RetainedSegment.single mean00_060)
    (RetainedSegment.single mean00_061))
    (RetainedSegment.join 62 1 1
    (RetainedSegment.single mean00_062)
    (RetainedSegment.single mean00_063))))

theorem spanE00V056 : Segment data00 dataPacked00 56 8 :=
  coveredE00V056.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V056
