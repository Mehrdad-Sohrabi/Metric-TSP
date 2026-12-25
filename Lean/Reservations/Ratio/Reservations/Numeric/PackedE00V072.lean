import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_072_a4 :
    check data00 dataPacked00 72 (Count.a4 72) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_072_a3 :
    check data00 dataPacked00 72 (Count.a3 72) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_072_a2 :
    check data00 dataPacked00 72 (Count.a2 72) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_072_a1 :
    check data00 dataPacked00 72 (Count.a1 72) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_072 : Retained data00 dataPacked00 false 72 := by
  refine accept mean00_072_a4 ?_
  refine accept mean00_072_a3 ?_
  refine accept mean00_072_a2 ?_
  refine accept mean00_072_a1 ?_
  simp

private theorem mean00_073_a4 :
    check data00 dataPacked00 73 (Count.a4 73) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_073_a3 :
    check data00 dataPacked00 73 (Count.a3 73) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_073_a2 :
    check data00 dataPacked00 73 (Count.a2 73) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_073_a1 :
    check data00 dataPacked00 73 (Count.a1 73) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_073 : Retained data00 dataPacked00 false 73 := by
  refine accept mean00_073_a4 ?_
  refine accept mean00_073_a3 ?_
  refine accept mean00_073_a2 ?_
  refine accept mean00_073_a1 ?_
  simp

private theorem mean00_074_a4 :
    check data00 dataPacked00 74 (Count.a4 74) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_074_a3 :
    check data00 dataPacked00 74 (Count.a3 74) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_074_a2 :
    check data00 dataPacked00 74 (Count.a2 74) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_074_a1 :
    check data00 dataPacked00 74 (Count.a1 74) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_074 : Retained data00 dataPacked00 false 74 := by
  refine accept mean00_074_a4 ?_
  refine accept mean00_074_a3 ?_
  refine accept mean00_074_a2 ?_
  refine accept mean00_074_a1 ?_
  simp

private theorem mean00_075_a4 :
    check data00 dataPacked00 75 (Count.a4 75) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_075_a3 :
    check data00 dataPacked00 75 (Count.a3 75) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_075_a2 :
    check data00 dataPacked00 75 (Count.a2 75) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_075_a1 :
    check data00 dataPacked00 75 (Count.a1 75) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_075 : Retained data00 dataPacked00 false 75 := by
  refine accept mean00_075_a4 ?_
  refine accept mean00_075_a3 ?_
  refine accept mean00_075_a2 ?_
  refine accept mean00_075_a1 ?_
  simp

private theorem mean00_076_a4 :
    check data00 dataPacked00 76 (Count.a4 76) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_076_a3 :
    check data00 dataPacked00 76 (Count.a3 76) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_076_a2 :
    check data00 dataPacked00 76 (Count.a2 76) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_076_a1 :
    check data00 dataPacked00 76 (Count.a1 76) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_076 : Retained data00 dataPacked00 false 76 := by
  refine accept mean00_076_a4 ?_
  refine accept mean00_076_a3 ?_
  refine accept mean00_076_a2 ?_
  refine accept mean00_076_a1 ?_
  simp

private theorem mean00_077_a4 :
    check data00 dataPacked00 77 (Count.a4 77) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_077_a3 :
    check data00 dataPacked00 77 (Count.a3 77) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_077_a2 :
    check data00 dataPacked00 77 (Count.a2 77) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_077_a1 :
    check data00 dataPacked00 77 (Count.a1 77) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_077 : Retained data00 dataPacked00 false 77 := by
  refine accept mean00_077_a4 ?_
  refine accept mean00_077_a3 ?_
  refine accept mean00_077_a2 ?_
  refine accept mean00_077_a1 ?_
  simp

private theorem mean00_078_a4 :
    check data00 dataPacked00 78 (Count.a4 78) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_078_a3 :
    check data00 dataPacked00 78 (Count.a3 78) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_078_a2 :
    check data00 dataPacked00 78 (Count.a2 78) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_078_a1 :
    check data00 dataPacked00 78 (Count.a1 78) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_078 : Retained data00 dataPacked00 false 78 := by
  refine accept mean00_078_a4 ?_
  refine accept mean00_078_a3 ?_
  refine accept mean00_078_a2 ?_
  refine accept mean00_078_a1 ?_
  simp

private theorem mean00_079_a4 :
    check data00 dataPacked00 79 (Count.a4 79) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_079_a3 :
    check data00 dataPacked00 79 (Count.a3 79) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_079_a2 :
    check data00 dataPacked00 79 (Count.a2 79) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_079_a1 :
    check data00 dataPacked00 79 (Count.a1 79) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_079 : Retained data00 dataPacked00 false 79 := by
  refine accept mean00_079_a4 ?_
  refine accept mean00_079_a3 ?_
  refine accept mean00_079_a2 ?_
  refine accept mean00_079_a1 ?_
  simp

theorem coveredE00V072 : RetainedSegment data00 dataPacked00 false 72 8 :=
  (RetainedSegment.join 72 4 4
    (RetainedSegment.join 72 2 2
    (RetainedSegment.join 72 1 1
    (RetainedSegment.single mean00_072)
    (RetainedSegment.single mean00_073))
    (RetainedSegment.join 74 1 1
    (RetainedSegment.single mean00_074)
    (RetainedSegment.single mean00_075)))
    (RetainedSegment.join 76 2 2
    (RetainedSegment.join 76 1 1
    (RetainedSegment.single mean00_076)
    (RetainedSegment.single mean00_077))
    (RetainedSegment.join 78 1 1
    (RetainedSegment.single mean00_078)
    (RetainedSegment.single mean00_079))))

theorem spanE00V072 : Segment data00 dataPacked00 72 8 :=
  coveredE00V072.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V072
