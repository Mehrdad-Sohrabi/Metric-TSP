import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_088_a4 :
    check data00 dataPacked00 88 (Count.a4 88) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_088_a3 :
    check data00 dataPacked00 88 (Count.a3 88) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_088_a2 :
    check data00 dataPacked00 88 (Count.a2 88) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_088_a1 :
    check data00 dataPacked00 88 (Count.a1 88) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_088 : Retained data00 dataPacked00 false 88 := by
  refine accept mean00_088_a4 ?_
  refine accept mean00_088_a3 ?_
  refine accept mean00_088_a2 ?_
  refine accept mean00_088_a1 ?_
  simp

private theorem mean00_089_a4 :
    check data00 dataPacked00 89 (Count.a4 89) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_089_a3 :
    check data00 dataPacked00 89 (Count.a3 89) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_089_a2 :
    check data00 dataPacked00 89 (Count.a2 89) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_089_a1 :
    check data00 dataPacked00 89 (Count.a1 89) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_089 : Retained data00 dataPacked00 false 89 := by
  refine accept mean00_089_a4 ?_
  refine accept mean00_089_a3 ?_
  refine accept mean00_089_a2 ?_
  refine accept mean00_089_a1 ?_
  simp

private theorem mean00_090_a4 :
    check data00 dataPacked00 90 (Count.a4 90) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_090_a3 :
    check data00 dataPacked00 90 (Count.a3 90) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_090_a2 :
    check data00 dataPacked00 90 (Count.a2 90) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_090_a1 :
    check data00 dataPacked00 90 (Count.a1 90) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_090 : Retained data00 dataPacked00 false 90 := by
  refine accept mean00_090_a4 ?_
  refine accept mean00_090_a3 ?_
  refine accept mean00_090_a2 ?_
  refine accept mean00_090_a1 ?_
  simp

private theorem mean00_091_a4 :
    check data00 dataPacked00 91 (Count.a4 91) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_091_a3 :
    check data00 dataPacked00 91 (Count.a3 91) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_091_a2 :
    check data00 dataPacked00 91 (Count.a2 91) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_091_a1 :
    check data00 dataPacked00 91 (Count.a1 91) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_091 : Retained data00 dataPacked00 false 91 := by
  refine accept mean00_091_a4 ?_
  refine accept mean00_091_a3 ?_
  refine accept mean00_091_a2 ?_
  refine accept mean00_091_a1 ?_
  simp

private theorem mean00_092_a4 :
    check data00 dataPacked00 92 (Count.a4 92) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_092_a3 :
    check data00 dataPacked00 92 (Count.a3 92) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_092_a2 :
    check data00 dataPacked00 92 (Count.a2 92) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_092_a1 :
    check data00 dataPacked00 92 (Count.a1 92) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_092 : Retained data00 dataPacked00 false 92 := by
  refine accept mean00_092_a4 ?_
  refine accept mean00_092_a3 ?_
  refine accept mean00_092_a2 ?_
  refine accept mean00_092_a1 ?_
  simp

private theorem mean00_093_a4 :
    check data00 dataPacked00 93 (Count.a4 93) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_093_a3 :
    check data00 dataPacked00 93 (Count.a3 93) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_093_a2 :
    check data00 dataPacked00 93 (Count.a2 93) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_093_a1 :
    check data00 dataPacked00 93 (Count.a1 93) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_093 : Retained data00 dataPacked00 false 93 := by
  refine accept mean00_093_a4 ?_
  refine accept mean00_093_a3 ?_
  refine accept mean00_093_a2 ?_
  refine accept mean00_093_a1 ?_
  simp

private theorem mean00_094_a4 :
    check data00 dataPacked00 94 (Count.a4 94) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_094_a3 :
    check data00 dataPacked00 94 (Count.a3 94) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_094_a2 :
    check data00 dataPacked00 94 (Count.a2 94) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_094_a1 :
    check data00 dataPacked00 94 (Count.a1 94) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_094 : Retained data00 dataPacked00 false 94 := by
  refine accept mean00_094_a4 ?_
  refine accept mean00_094_a3 ?_
  refine accept mean00_094_a2 ?_
  refine accept mean00_094_a1 ?_
  simp

private theorem mean00_095_a4 :
    check data00 dataPacked00 95 (Count.a4 95) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_095_a3 :
    check data00 dataPacked00 95 (Count.a3 95) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_095_a2 :
    check data00 dataPacked00 95 (Count.a2 95) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_095_a1 :
    check data00 dataPacked00 95 (Count.a1 95) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_095 : Retained data00 dataPacked00 false 95 := by
  refine accept mean00_095_a4 ?_
  refine accept mean00_095_a3 ?_
  refine accept mean00_095_a2 ?_
  refine accept mean00_095_a1 ?_
  simp

theorem coveredE00V088 : RetainedSegment data00 dataPacked00 false 88 8 :=
  (RetainedSegment.join 88 4 4
    (RetainedSegment.join 88 2 2
    (RetainedSegment.join 88 1 1
    (RetainedSegment.single mean00_088)
    (RetainedSegment.single mean00_089))
    (RetainedSegment.join 90 1 1
    (RetainedSegment.single mean00_090)
    (RetainedSegment.single mean00_091)))
    (RetainedSegment.join 92 2 2
    (RetainedSegment.join 92 1 1
    (RetainedSegment.single mean00_092)
    (RetainedSegment.single mean00_093))
    (RetainedSegment.join 94 1 1
    (RetainedSegment.single mean00_094)
    (RetainedSegment.single mean00_095))))

theorem spanE00V088 : Segment data00 dataPacked00 88 8 :=
  coveredE00V088.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V088
