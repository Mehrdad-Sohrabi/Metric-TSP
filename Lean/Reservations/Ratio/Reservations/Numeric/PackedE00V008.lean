import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_008_a4 :
    check data00 dataPacked00 8 (Count.a4 8) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_008_a3 :
    check data00 dataPacked00 8 (Count.a3 8) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_008_a2 :
    check data00 dataPacked00 8 (Count.a2 8) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_008_a1 :
    check data00 dataPacked00 8 (Count.a1 8) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_008 : Retained data00 dataPacked00 false 8 := by
  refine accept mean00_008_a4 ?_
  refine accept mean00_008_a3 ?_
  refine accept mean00_008_a2 ?_
  refine accept mean00_008_a1 ?_
  simp

private theorem mean00_009_a4 :
    check data00 dataPacked00 9 (Count.a4 9) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_009_a3 :
    check data00 dataPacked00 9 (Count.a3 9) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_009_a2 :
    check data00 dataPacked00 9 (Count.a2 9) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_009_a1 :
    check data00 dataPacked00 9 (Count.a1 9) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_009 : Retained data00 dataPacked00 false 9 := by
  refine accept mean00_009_a4 ?_
  refine accept mean00_009_a3 ?_
  refine accept mean00_009_a2 ?_
  refine accept mean00_009_a1 ?_
  simp

private theorem mean00_010_a4 :
    check data00 dataPacked00 10 (Count.a4 10) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_010_a3 :
    check data00 dataPacked00 10 (Count.a3 10) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_010_a2 :
    check data00 dataPacked00 10 (Count.a2 10) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_010_a1 :
    check data00 dataPacked00 10 (Count.a1 10) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_010 : Retained data00 dataPacked00 false 10 := by
  refine accept mean00_010_a4 ?_
  refine accept mean00_010_a3 ?_
  refine accept mean00_010_a2 ?_
  refine accept mean00_010_a1 ?_
  simp

private theorem mean00_011_a4 :
    check data00 dataPacked00 11 (Count.a4 11) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_011_a3 :
    check data00 dataPacked00 11 (Count.a3 11) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_011_a2 :
    check data00 dataPacked00 11 (Count.a2 11) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_011_a1 :
    check data00 dataPacked00 11 (Count.a1 11) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_011 : Retained data00 dataPacked00 false 11 := by
  refine accept mean00_011_a4 ?_
  refine accept mean00_011_a3 ?_
  refine accept mean00_011_a2 ?_
  refine accept mean00_011_a1 ?_
  simp

private theorem mean00_012_a4 :
    check data00 dataPacked00 12 (Count.a4 12) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_012_a3 :
    check data00 dataPacked00 12 (Count.a3 12) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_012_a2 :
    check data00 dataPacked00 12 (Count.a2 12) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_012_a1 :
    check data00 dataPacked00 12 (Count.a1 12) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_012 : Retained data00 dataPacked00 false 12 := by
  refine accept mean00_012_a4 ?_
  refine accept mean00_012_a3 ?_
  refine accept mean00_012_a2 ?_
  refine accept mean00_012_a1 ?_
  simp

private theorem mean00_013_a4 :
    check data00 dataPacked00 13 (Count.a4 13) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_013_a3 :
    check data00 dataPacked00 13 (Count.a3 13) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_013_a2 :
    check data00 dataPacked00 13 (Count.a2 13) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_013_a1 :
    check data00 dataPacked00 13 (Count.a1 13) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_013 : Retained data00 dataPacked00 false 13 := by
  refine accept mean00_013_a4 ?_
  refine accept mean00_013_a3 ?_
  refine accept mean00_013_a2 ?_
  refine accept mean00_013_a1 ?_
  simp

private theorem mean00_014_a4 :
    check data00 dataPacked00 14 (Count.a4 14) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_014_a3 :
    check data00 dataPacked00 14 (Count.a3 14) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_014_a2 :
    check data00 dataPacked00 14 (Count.a2 14) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_014_a1 :
    check data00 dataPacked00 14 (Count.a1 14) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_014 : Retained data00 dataPacked00 false 14 := by
  refine accept mean00_014_a4 ?_
  refine accept mean00_014_a3 ?_
  refine accept mean00_014_a2 ?_
  refine accept mean00_014_a1 ?_
  simp

private theorem mean00_015_a4 :
    check data00 dataPacked00 15 (Count.a4 15) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_015_a3 :
    check data00 dataPacked00 15 (Count.a3 15) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_015_a2 :
    check data00 dataPacked00 15 (Count.a2 15) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_015_a1 :
    check data00 dataPacked00 15 (Count.a1 15) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_015 : Retained data00 dataPacked00 false 15 := by
  refine accept mean00_015_a4 ?_
  refine accept mean00_015_a3 ?_
  refine accept mean00_015_a2 ?_
  refine accept mean00_015_a1 ?_
  simp

theorem coveredE00V008 : RetainedSegment data00 dataPacked00 false 8 8 :=
  (RetainedSegment.join 8 4 4
    (RetainedSegment.join 8 2 2
    (RetainedSegment.join 8 1 1
    (RetainedSegment.single mean00_008)
    (RetainedSegment.single mean00_009))
    (RetainedSegment.join 10 1 1
    (RetainedSegment.single mean00_010)
    (RetainedSegment.single mean00_011)))
    (RetainedSegment.join 12 2 2
    (RetainedSegment.join 12 1 1
    (RetainedSegment.single mean00_012)
    (RetainedSegment.single mean00_013))
    (RetainedSegment.join 14 1 1
    (RetainedSegment.single mean00_014)
    (RetainedSegment.single mean00_015))))

theorem spanE00V008 : Segment data00 dataPacked00 8 8 :=
  coveredE00V008.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V008
