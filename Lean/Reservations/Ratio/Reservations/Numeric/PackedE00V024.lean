import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_024_a4 :
    check data00 dataPacked00 24 (Count.a4 24) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_024_a3 :
    check data00 dataPacked00 24 (Count.a3 24) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_024_a2 :
    check data00 dataPacked00 24 (Count.a2 24) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_024_a1 :
    check data00 dataPacked00 24 (Count.a1 24) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_024 : Retained data00 dataPacked00 false 24 := by
  refine accept mean00_024_a4 ?_
  refine accept mean00_024_a3 ?_
  refine accept mean00_024_a2 ?_
  refine accept mean00_024_a1 ?_
  simp

private theorem mean00_025_a4 :
    check data00 dataPacked00 25 (Count.a4 25) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_025_a3 :
    check data00 dataPacked00 25 (Count.a3 25) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_025_a2 :
    check data00 dataPacked00 25 (Count.a2 25) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_025_a1 :
    check data00 dataPacked00 25 (Count.a1 25) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_025 : Retained data00 dataPacked00 false 25 := by
  refine accept mean00_025_a4 ?_
  refine accept mean00_025_a3 ?_
  refine accept mean00_025_a2 ?_
  refine accept mean00_025_a1 ?_
  simp

private theorem mean00_026_a4 :
    check data00 dataPacked00 26 (Count.a4 26) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_026_a3 :
    check data00 dataPacked00 26 (Count.a3 26) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_026_a2 :
    check data00 dataPacked00 26 (Count.a2 26) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_026_a1 :
    check data00 dataPacked00 26 (Count.a1 26) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_026 : Retained data00 dataPacked00 false 26 := by
  refine accept mean00_026_a4 ?_
  refine accept mean00_026_a3 ?_
  refine accept mean00_026_a2 ?_
  refine accept mean00_026_a1 ?_
  simp

private theorem mean00_027_a4 :
    check data00 dataPacked00 27 (Count.a4 27) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_027_a3 :
    check data00 dataPacked00 27 (Count.a3 27) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_027_a2 :
    check data00 dataPacked00 27 (Count.a2 27) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_027_a1 :
    check data00 dataPacked00 27 (Count.a1 27) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_027 : Retained data00 dataPacked00 false 27 := by
  refine accept mean00_027_a4 ?_
  refine accept mean00_027_a3 ?_
  refine accept mean00_027_a2 ?_
  refine accept mean00_027_a1 ?_
  simp

private theorem mean00_028_a4 :
    check data00 dataPacked00 28 (Count.a4 28) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_028_a3 :
    check data00 dataPacked00 28 (Count.a3 28) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_028_a2 :
    check data00 dataPacked00 28 (Count.a2 28) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_028_a1 :
    check data00 dataPacked00 28 (Count.a1 28) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_028 : Retained data00 dataPacked00 false 28 := by
  refine accept mean00_028_a4 ?_
  refine accept mean00_028_a3 ?_
  refine accept mean00_028_a2 ?_
  refine accept mean00_028_a1 ?_
  simp

private theorem mean00_029_a4 :
    check data00 dataPacked00 29 (Count.a4 29) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_029_a3 :
    check data00 dataPacked00 29 (Count.a3 29) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_029_a2 :
    check data00 dataPacked00 29 (Count.a2 29) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_029_a1 :
    check data00 dataPacked00 29 (Count.a1 29) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_029 : Retained data00 dataPacked00 false 29 := by
  refine accept mean00_029_a4 ?_
  refine accept mean00_029_a3 ?_
  refine accept mean00_029_a2 ?_
  refine accept mean00_029_a1 ?_
  simp

private theorem mean00_030_a4 :
    check data00 dataPacked00 30 (Count.a4 30) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_030_a3 :
    check data00 dataPacked00 30 (Count.a3 30) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_030_a2 :
    check data00 dataPacked00 30 (Count.a2 30) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_030_a1 :
    check data00 dataPacked00 30 (Count.a1 30) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_030 : Retained data00 dataPacked00 false 30 := by
  refine accept mean00_030_a4 ?_
  refine accept mean00_030_a3 ?_
  refine accept mean00_030_a2 ?_
  refine accept mean00_030_a1 ?_
  simp

private theorem mean00_031_a4 :
    check data00 dataPacked00 31 (Count.a4 31) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_031_a3 :
    check data00 dataPacked00 31 (Count.a3 31) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_031_a2 :
    check data00 dataPacked00 31 (Count.a2 31) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_031_a1 :
    check data00 dataPacked00 31 (Count.a1 31) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_031 : Retained data00 dataPacked00 false 31 := by
  refine accept mean00_031_a4 ?_
  refine accept mean00_031_a3 ?_
  refine accept mean00_031_a2 ?_
  refine accept mean00_031_a1 ?_
  simp

theorem coveredE00V024 : RetainedSegment data00 dataPacked00 false 24 8 :=
  (RetainedSegment.join 24 4 4
    (RetainedSegment.join 24 2 2
    (RetainedSegment.join 24 1 1
    (RetainedSegment.single mean00_024)
    (RetainedSegment.single mean00_025))
    (RetainedSegment.join 26 1 1
    (RetainedSegment.single mean00_026)
    (RetainedSegment.single mean00_027)))
    (RetainedSegment.join 28 2 2
    (RetainedSegment.join 28 1 1
    (RetainedSegment.single mean00_028)
    (RetainedSegment.single mean00_029))
    (RetainedSegment.join 30 1 1
    (RetainedSegment.single mean00_030)
    (RetainedSegment.single mean00_031))))

theorem spanE00V024 : Segment data00 dataPacked00 24 8 :=
  coveredE00V024.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V024
