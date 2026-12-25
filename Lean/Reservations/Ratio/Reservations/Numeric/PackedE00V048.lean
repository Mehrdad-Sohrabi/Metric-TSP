import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_048_a4 :
    check data00 dataPacked00 48 (Count.a4 48) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_048_a3 :
    check data00 dataPacked00 48 (Count.a3 48) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_048_a2 :
    check data00 dataPacked00 48 (Count.a2 48) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_048_a1 :
    check data00 dataPacked00 48 (Count.a1 48) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_048 : Retained data00 dataPacked00 false 48 := by
  refine accept mean00_048_a4 ?_
  refine accept mean00_048_a3 ?_
  refine accept mean00_048_a2 ?_
  refine accept mean00_048_a1 ?_
  simp

private theorem mean00_049_a4 :
    check data00 dataPacked00 49 (Count.a4 49) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_049_a3 :
    check data00 dataPacked00 49 (Count.a3 49) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_049_a2 :
    check data00 dataPacked00 49 (Count.a2 49) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_049_a1 :
    check data00 dataPacked00 49 (Count.a1 49) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_049 : Retained data00 dataPacked00 false 49 := by
  refine accept mean00_049_a4 ?_
  refine accept mean00_049_a3 ?_
  refine accept mean00_049_a2 ?_
  refine accept mean00_049_a1 ?_
  simp

private theorem mean00_050_a4 :
    check data00 dataPacked00 50 (Count.a4 50) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_050_a3 :
    check data00 dataPacked00 50 (Count.a3 50) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_050_a2 :
    check data00 dataPacked00 50 (Count.a2 50) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_050_a1 :
    check data00 dataPacked00 50 (Count.a1 50) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_050 : Retained data00 dataPacked00 false 50 := by
  refine accept mean00_050_a4 ?_
  refine accept mean00_050_a3 ?_
  refine accept mean00_050_a2 ?_
  refine accept mean00_050_a1 ?_
  simp

private theorem mean00_051_a4 :
    check data00 dataPacked00 51 (Count.a4 51) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_051_a3 :
    check data00 dataPacked00 51 (Count.a3 51) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_051_a2 :
    check data00 dataPacked00 51 (Count.a2 51) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_051_a1 :
    check data00 dataPacked00 51 (Count.a1 51) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_051 : Retained data00 dataPacked00 false 51 := by
  refine accept mean00_051_a4 ?_
  refine accept mean00_051_a3 ?_
  refine accept mean00_051_a2 ?_
  refine accept mean00_051_a1 ?_
  simp

private theorem mean00_052_a4 :
    check data00 dataPacked00 52 (Count.a4 52) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_052_a3 :
    check data00 dataPacked00 52 (Count.a3 52) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_052_a2 :
    check data00 dataPacked00 52 (Count.a2 52) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_052_a1 :
    check data00 dataPacked00 52 (Count.a1 52) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_052 : Retained data00 dataPacked00 false 52 := by
  refine accept mean00_052_a4 ?_
  refine accept mean00_052_a3 ?_
  refine accept mean00_052_a2 ?_
  refine accept mean00_052_a1 ?_
  simp

private theorem mean00_053_a4 :
    check data00 dataPacked00 53 (Count.a4 53) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_053_a3 :
    check data00 dataPacked00 53 (Count.a3 53) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_053_a2 :
    check data00 dataPacked00 53 (Count.a2 53) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_053_a1 :
    check data00 dataPacked00 53 (Count.a1 53) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_053 : Retained data00 dataPacked00 false 53 := by
  refine accept mean00_053_a4 ?_
  refine accept mean00_053_a3 ?_
  refine accept mean00_053_a2 ?_
  refine accept mean00_053_a1 ?_
  simp

private theorem mean00_054_a4 :
    check data00 dataPacked00 54 (Count.a4 54) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_054_a3 :
    check data00 dataPacked00 54 (Count.a3 54) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_054_a2 :
    check data00 dataPacked00 54 (Count.a2 54) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_054_a1 :
    check data00 dataPacked00 54 (Count.a1 54) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_054 : Retained data00 dataPacked00 false 54 := by
  refine accept mean00_054_a4 ?_
  refine accept mean00_054_a3 ?_
  refine accept mean00_054_a2 ?_
  refine accept mean00_054_a1 ?_
  simp

private theorem mean00_055_a4 :
    check data00 dataPacked00 55 (Count.a4 55) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_055_a3 :
    check data00 dataPacked00 55 (Count.a3 55) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_055_a2 :
    check data00 dataPacked00 55 (Count.a2 55) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_055_a1 :
    check data00 dataPacked00 55 (Count.a1 55) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_055 : Retained data00 dataPacked00 false 55 := by
  refine accept mean00_055_a4 ?_
  refine accept mean00_055_a3 ?_
  refine accept mean00_055_a2 ?_
  refine accept mean00_055_a1 ?_
  simp

theorem coveredE00V048 : RetainedSegment data00 dataPacked00 false 48 8 :=
  (RetainedSegment.join 48 4 4
    (RetainedSegment.join 48 2 2
    (RetainedSegment.join 48 1 1
    (RetainedSegment.single mean00_048)
    (RetainedSegment.single mean00_049))
    (RetainedSegment.join 50 1 1
    (RetainedSegment.single mean00_050)
    (RetainedSegment.single mean00_051)))
    (RetainedSegment.join 52 2 2
    (RetainedSegment.join 52 1 1
    (RetainedSegment.single mean00_052)
    (RetainedSegment.single mean00_053))
    (RetainedSegment.join 54 1 1
    (RetainedSegment.single mean00_054)
    (RetainedSegment.single mean00_055))))

theorem spanE00V048 : Segment data00 dataPacked00 48 8 :=
  coveredE00V048.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V048
