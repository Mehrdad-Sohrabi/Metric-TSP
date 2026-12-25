import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_000_a4 :
    check data00 dataPacked00 0 (Count.a4 0) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_000_a3 :
    check data00 dataPacked00 0 (Count.a3 0) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_000_a2 :
    check data00 dataPacked00 0 (Count.a2 0) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_000_a1 :
    check data00 dataPacked00 0 (Count.a1 0) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_000 : Retained data00 dataPacked00 false 0 := by
  refine accept mean00_000_a4 ?_
  refine accept mean00_000_a3 ?_
  refine accept mean00_000_a2 ?_
  refine accept mean00_000_a1 ?_
  simp

private theorem mean00_001_a4 :
    check data00 dataPacked00 1 (Count.a4 1) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_001_a3 :
    check data00 dataPacked00 1 (Count.a3 1) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_001_a2 :
    check data00 dataPacked00 1 (Count.a2 1) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_001_a1 :
    check data00 dataPacked00 1 (Count.a1 1) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_001 : Retained data00 dataPacked00 false 1 := by
  refine accept mean00_001_a4 ?_
  refine accept mean00_001_a3 ?_
  refine accept mean00_001_a2 ?_
  refine accept mean00_001_a1 ?_
  simp

private theorem mean00_002_a4 :
    check data00 dataPacked00 2 (Count.a4 2) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_002_a3 :
    check data00 dataPacked00 2 (Count.a3 2) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_002_a2 :
    check data00 dataPacked00 2 (Count.a2 2) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_002_a1 :
    check data00 dataPacked00 2 (Count.a1 2) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_002 : Retained data00 dataPacked00 false 2 := by
  refine accept mean00_002_a4 ?_
  refine accept mean00_002_a3 ?_
  refine accept mean00_002_a2 ?_
  refine accept mean00_002_a1 ?_
  simp

private theorem mean00_003_a4 :
    check data00 dataPacked00 3 (Count.a4 3) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_003_a3 :
    check data00 dataPacked00 3 (Count.a3 3) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_003_a2 :
    check data00 dataPacked00 3 (Count.a2 3) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_003_a1 :
    check data00 dataPacked00 3 (Count.a1 3) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_003 : Retained data00 dataPacked00 false 3 := by
  refine accept mean00_003_a4 ?_
  refine accept mean00_003_a3 ?_
  refine accept mean00_003_a2 ?_
  refine accept mean00_003_a1 ?_
  simp

private theorem mean00_004_a4 :
    check data00 dataPacked00 4 (Count.a4 4) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_004_a3 :
    check data00 dataPacked00 4 (Count.a3 4) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_004_a2 :
    check data00 dataPacked00 4 (Count.a2 4) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_004_a1 :
    check data00 dataPacked00 4 (Count.a1 4) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_004 : Retained data00 dataPacked00 false 4 := by
  refine accept mean00_004_a4 ?_
  refine accept mean00_004_a3 ?_
  refine accept mean00_004_a2 ?_
  refine accept mean00_004_a1 ?_
  simp

private theorem mean00_005_a4 :
    check data00 dataPacked00 5 (Count.a4 5) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_005_a3 :
    check data00 dataPacked00 5 (Count.a3 5) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_005_a2 :
    check data00 dataPacked00 5 (Count.a2 5) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_005_a1 :
    check data00 dataPacked00 5 (Count.a1 5) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_005 : Retained data00 dataPacked00 false 5 := by
  refine accept mean00_005_a4 ?_
  refine accept mean00_005_a3 ?_
  refine accept mean00_005_a2 ?_
  refine accept mean00_005_a1 ?_
  simp

private theorem mean00_006_a4 :
    check data00 dataPacked00 6 (Count.a4 6) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_006_a3 :
    check data00 dataPacked00 6 (Count.a3 6) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_006_a2 :
    check data00 dataPacked00 6 (Count.a2 6) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_006_a1 :
    check data00 dataPacked00 6 (Count.a1 6) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_006 : Retained data00 dataPacked00 false 6 := by
  refine accept mean00_006_a4 ?_
  refine accept mean00_006_a3 ?_
  refine accept mean00_006_a2 ?_
  refine accept mean00_006_a1 ?_
  simp

private theorem mean00_007_a4 :
    check data00 dataPacked00 7 (Count.a4 7) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_007_a3 :
    check data00 dataPacked00 7 (Count.a3 7) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_007_a2 :
    check data00 dataPacked00 7 (Count.a2 7) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_007_a1 :
    check data00 dataPacked00 7 (Count.a1 7) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_007 : Retained data00 dataPacked00 false 7 := by
  refine accept mean00_007_a4 ?_
  refine accept mean00_007_a3 ?_
  refine accept mean00_007_a2 ?_
  refine accept mean00_007_a1 ?_
  simp

theorem coveredE00V000 : RetainedSegment data00 dataPacked00 false 0 8 :=
  (RetainedSegment.join 0 4 4
    (RetainedSegment.join 0 2 2
    (RetainedSegment.join 0 1 1
    (RetainedSegment.single mean00_000)
    (RetainedSegment.single mean00_001))
    (RetainedSegment.join 2 1 1
    (RetainedSegment.single mean00_002)
    (RetainedSegment.single mean00_003)))
    (RetainedSegment.join 4 2 2
    (RetainedSegment.join 4 1 1
    (RetainedSegment.single mean00_004)
    (RetainedSegment.single mean00_005))
    (RetainedSegment.join 6 1 1
    (RetainedSegment.single mean00_006)
    (RetainedSegment.single mean00_007))))

theorem spanE00V000 : Segment data00 dataPacked00 0 8 :=
  coveredE00V000.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V000
