import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_016_a4 :
    check data00 dataPacked00 16 (Count.a4 16) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_016_a3 :
    check data00 dataPacked00 16 (Count.a3 16) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_016_a2 :
    check data00 dataPacked00 16 (Count.a2 16) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_016_a1 :
    check data00 dataPacked00 16 (Count.a1 16) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_016 : Retained data00 dataPacked00 false 16 := by
  refine accept mean00_016_a4 ?_
  refine accept mean00_016_a3 ?_
  refine accept mean00_016_a2 ?_
  refine accept mean00_016_a1 ?_
  simp

private theorem mean00_017_a4 :
    check data00 dataPacked00 17 (Count.a4 17) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_017_a3 :
    check data00 dataPacked00 17 (Count.a3 17) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_017_a2 :
    check data00 dataPacked00 17 (Count.a2 17) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_017_a1 :
    check data00 dataPacked00 17 (Count.a1 17) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_017 : Retained data00 dataPacked00 false 17 := by
  refine accept mean00_017_a4 ?_
  refine accept mean00_017_a3 ?_
  refine accept mean00_017_a2 ?_
  refine accept mean00_017_a1 ?_
  simp

private theorem mean00_018_a4 :
    check data00 dataPacked00 18 (Count.a4 18) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_018_a3 :
    check data00 dataPacked00 18 (Count.a3 18) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_018_a2 :
    check data00 dataPacked00 18 (Count.a2 18) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_018_a1 :
    check data00 dataPacked00 18 (Count.a1 18) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_018 : Retained data00 dataPacked00 false 18 := by
  refine accept mean00_018_a4 ?_
  refine accept mean00_018_a3 ?_
  refine accept mean00_018_a2 ?_
  refine accept mean00_018_a1 ?_
  simp

private theorem mean00_019_a4 :
    check data00 dataPacked00 19 (Count.a4 19) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_019_a3 :
    check data00 dataPacked00 19 (Count.a3 19) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_019_a2 :
    check data00 dataPacked00 19 (Count.a2 19) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_019_a1 :
    check data00 dataPacked00 19 (Count.a1 19) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_019 : Retained data00 dataPacked00 false 19 := by
  refine accept mean00_019_a4 ?_
  refine accept mean00_019_a3 ?_
  refine accept mean00_019_a2 ?_
  refine accept mean00_019_a1 ?_
  simp

private theorem mean00_020_a4 :
    check data00 dataPacked00 20 (Count.a4 20) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_020_a3 :
    check data00 dataPacked00 20 (Count.a3 20) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_020_a2 :
    check data00 dataPacked00 20 (Count.a2 20) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_020_a1 :
    check data00 dataPacked00 20 (Count.a1 20) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_020 : Retained data00 dataPacked00 false 20 := by
  refine accept mean00_020_a4 ?_
  refine accept mean00_020_a3 ?_
  refine accept mean00_020_a2 ?_
  refine accept mean00_020_a1 ?_
  simp

private theorem mean00_021_a4 :
    check data00 dataPacked00 21 (Count.a4 21) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_021_a3 :
    check data00 dataPacked00 21 (Count.a3 21) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_021_a2 :
    check data00 dataPacked00 21 (Count.a2 21) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_021_a1 :
    check data00 dataPacked00 21 (Count.a1 21) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_021 : Retained data00 dataPacked00 false 21 := by
  refine accept mean00_021_a4 ?_
  refine accept mean00_021_a3 ?_
  refine accept mean00_021_a2 ?_
  refine accept mean00_021_a1 ?_
  simp

private theorem mean00_022_a4 :
    check data00 dataPacked00 22 (Count.a4 22) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_022_a3 :
    check data00 dataPacked00 22 (Count.a3 22) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_022_a2 :
    check data00 dataPacked00 22 (Count.a2 22) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_022_a1 :
    check data00 dataPacked00 22 (Count.a1 22) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_022 : Retained data00 dataPacked00 false 22 := by
  refine accept mean00_022_a4 ?_
  refine accept mean00_022_a3 ?_
  refine accept mean00_022_a2 ?_
  refine accept mean00_022_a1 ?_
  simp

private theorem mean00_023_a4 :
    check data00 dataPacked00 23 (Count.a4 23) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_023_a3 :
    check data00 dataPacked00 23 (Count.a3 23) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_023_a2 :
    check data00 dataPacked00 23 (Count.a2 23) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_023_a1 :
    check data00 dataPacked00 23 (Count.a1 23) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_023 : Retained data00 dataPacked00 false 23 := by
  refine accept mean00_023_a4 ?_
  refine accept mean00_023_a3 ?_
  refine accept mean00_023_a2 ?_
  refine accept mean00_023_a1 ?_
  simp

theorem coveredE00V016 : RetainedSegment data00 dataPacked00 false 16 8 :=
  (RetainedSegment.join 16 4 4
    (RetainedSegment.join 16 2 2
    (RetainedSegment.join 16 1 1
    (RetainedSegment.single mean00_016)
    (RetainedSegment.single mean00_017))
    (RetainedSegment.join 18 1 1
    (RetainedSegment.single mean00_018)
    (RetainedSegment.single mean00_019)))
    (RetainedSegment.join 20 2 2
    (RetainedSegment.join 20 1 1
    (RetainedSegment.single mean00_020)
    (RetainedSegment.single mean00_021))
    (RetainedSegment.join 22 1 1
    (RetainedSegment.single mean00_022)
    (RetainedSegment.single mean00_023))))

theorem spanE00V016 : Segment data00 dataPacked00 16 8 :=
  coveredE00V016.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V016
