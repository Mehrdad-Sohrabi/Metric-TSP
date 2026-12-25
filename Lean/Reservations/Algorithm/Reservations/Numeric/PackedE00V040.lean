import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_040_a4 :
    check data00 dataPacked00 40 (Count.a4 40) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_040_a3 :
    check data00 dataPacked00 40 (Count.a3 40) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_040_a2 :
    check data00 dataPacked00 40 (Count.a2 40) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_040_a1 :
    check data00 dataPacked00 40 (Count.a1 40) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_040 : Retained data00 dataPacked00 false 40 := by
  refine accept mean00_040_a4 ?_
  refine accept mean00_040_a3 ?_
  refine accept mean00_040_a2 ?_
  refine accept mean00_040_a1 ?_
  simp

private theorem mean00_041_a4 :
    check data00 dataPacked00 41 (Count.a4 41) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_041_a3 :
    check data00 dataPacked00 41 (Count.a3 41) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_041_a2 :
    check data00 dataPacked00 41 (Count.a2 41) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_041_a1 :
    check data00 dataPacked00 41 (Count.a1 41) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_041 : Retained data00 dataPacked00 false 41 := by
  refine accept mean00_041_a4 ?_
  refine accept mean00_041_a3 ?_
  refine accept mean00_041_a2 ?_
  refine accept mean00_041_a1 ?_
  simp

private theorem mean00_042_a4 :
    check data00 dataPacked00 42 (Count.a4 42) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_042_a3 :
    check data00 dataPacked00 42 (Count.a3 42) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_042_a2 :
    check data00 dataPacked00 42 (Count.a2 42) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_042_a1 :
    check data00 dataPacked00 42 (Count.a1 42) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_042 : Retained data00 dataPacked00 false 42 := by
  refine accept mean00_042_a4 ?_
  refine accept mean00_042_a3 ?_
  refine accept mean00_042_a2 ?_
  refine accept mean00_042_a1 ?_
  simp

private theorem mean00_043_a4 :
    check data00 dataPacked00 43 (Count.a4 43) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_043_a3 :
    check data00 dataPacked00 43 (Count.a3 43) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_043_a2 :
    check data00 dataPacked00 43 (Count.a2 43) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_043_a1 :
    check data00 dataPacked00 43 (Count.a1 43) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_043 : Retained data00 dataPacked00 false 43 := by
  refine accept mean00_043_a4 ?_
  refine accept mean00_043_a3 ?_
  refine accept mean00_043_a2 ?_
  refine accept mean00_043_a1 ?_
  simp

private theorem mean00_044_a4 :
    check data00 dataPacked00 44 (Count.a4 44) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_044_a3 :
    check data00 dataPacked00 44 (Count.a3 44) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_044_a2 :
    check data00 dataPacked00 44 (Count.a2 44) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_044_a1 :
    check data00 dataPacked00 44 (Count.a1 44) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_044 : Retained data00 dataPacked00 false 44 := by
  refine accept mean00_044_a4 ?_
  refine accept mean00_044_a3 ?_
  refine accept mean00_044_a2 ?_
  refine accept mean00_044_a1 ?_
  simp

private theorem mean00_045_a4 :
    check data00 dataPacked00 45 (Count.a4 45) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_045_a3 :
    check data00 dataPacked00 45 (Count.a3 45) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_045_a2 :
    check data00 dataPacked00 45 (Count.a2 45) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_045_a1 :
    check data00 dataPacked00 45 (Count.a1 45) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_045 : Retained data00 dataPacked00 false 45 := by
  refine accept mean00_045_a4 ?_
  refine accept mean00_045_a3 ?_
  refine accept mean00_045_a2 ?_
  refine accept mean00_045_a1 ?_
  simp

private theorem mean00_046_a4 :
    check data00 dataPacked00 46 (Count.a4 46) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_046_a3 :
    check data00 dataPacked00 46 (Count.a3 46) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_046_a2 :
    check data00 dataPacked00 46 (Count.a2 46) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_046_a1 :
    check data00 dataPacked00 46 (Count.a1 46) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_046 : Retained data00 dataPacked00 false 46 := by
  refine accept mean00_046_a4 ?_
  refine accept mean00_046_a3 ?_
  refine accept mean00_046_a2 ?_
  refine accept mean00_046_a1 ?_
  simp

private theorem mean00_047_a4 :
    check data00 dataPacked00 47 (Count.a4 47) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_047_a3 :
    check data00 dataPacked00 47 (Count.a3 47) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_047_a2 :
    check data00 dataPacked00 47 (Count.a2 47) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_047_a1 :
    check data00 dataPacked00 47 (Count.a1 47) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_047 : Retained data00 dataPacked00 false 47 := by
  refine accept mean00_047_a4 ?_
  refine accept mean00_047_a3 ?_
  refine accept mean00_047_a2 ?_
  refine accept mean00_047_a1 ?_
  simp

theorem coveredE00V040 : RetainedSegment data00 dataPacked00 false 40 8 :=
  (RetainedSegment.join 40 4 4
    (RetainedSegment.join 40 2 2
    (RetainedSegment.join 40 1 1
    (RetainedSegment.single mean00_040)
    (RetainedSegment.single mean00_041))
    (RetainedSegment.join 42 1 1
    (RetainedSegment.single mean00_042)
    (RetainedSegment.single mean00_043)))
    (RetainedSegment.join 44 2 2
    (RetainedSegment.join 44 1 1
    (RetainedSegment.single mean00_044)
    (RetainedSegment.single mean00_045))
    (RetainedSegment.join 46 1 1
    (RetainedSegment.single mean00_046)
    (RetainedSegment.single mean00_047))))

theorem spanE00V040 : Segment data00 dataPacked00 40 8 :=
  coveredE00V040.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V040
