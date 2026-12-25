import Reservations.CloudPackedCoverage
import Reservations.UltraData04

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean04_296_a4 :
    check data04 dataPacked04 296 (Count.a4 296) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_296_a3 :
    check data04 dataPacked04 296 (Count.a3 296) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_296_b4 :
    check data04 dataPacked04 296 (Count.b4 296) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_296_b3 :
    check data04 dataPacked04 296 (Count.b3 296) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_296_c4 :
    check data04 dataPacked04 296 (Count.c4 296) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_296_c3 :
    check data04 dataPacked04 296 (Count.c3 296) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_296 : Retained data04 dataPacked04 false 296 := by
  refine accept mean04_296_a4 ?_
  refine accept mean04_296_a3 ?_
  refine accept mean04_296_b4 ?_
  refine accept mean04_296_b3 ?_
  refine accept mean04_296_c4 ?_
  refine accept mean04_296_c3 ?_
  simp

private theorem mean04_297_a4 :
    check data04 dataPacked04 297 (Count.a4 297) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_297_a3 :
    check data04 dataPacked04 297 (Count.a3 297) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_297_b4 :
    check data04 dataPacked04 297 (Count.b4 297) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_297_b3 :
    check data04 dataPacked04 297 (Count.b3 297) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_297_c4 :
    check data04 dataPacked04 297 (Count.c4 297) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_297_c3 :
    check data04 dataPacked04 297 (Count.c3 297) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_297 : Retained data04 dataPacked04 false 297 := by
  refine accept mean04_297_a4 ?_
  refine accept mean04_297_a3 ?_
  refine accept mean04_297_b4 ?_
  refine accept mean04_297_b3 ?_
  refine accept mean04_297_c4 ?_
  refine accept mean04_297_c3 ?_
  simp

private theorem mean04_298_a4 :
    check data04 dataPacked04 298 (Count.a4 298) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_298_a3 :
    check data04 dataPacked04 298 (Count.a3 298) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_298_b4 :
    check data04 dataPacked04 298 (Count.b4 298) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_298_b3 :
    check data04 dataPacked04 298 (Count.b3 298) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_298_c4 :
    check data04 dataPacked04 298 (Count.c4 298) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_298_c3 :
    check data04 dataPacked04 298 (Count.c3 298) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_298 : Retained data04 dataPacked04 false 298 := by
  refine accept mean04_298_a4 ?_
  refine accept mean04_298_a3 ?_
  refine accept mean04_298_b4 ?_
  refine accept mean04_298_b3 ?_
  refine accept mean04_298_c4 ?_
  refine accept mean04_298_c3 ?_
  simp

private theorem mean04_299_a4 :
    check data04 dataPacked04 299 (Count.a4 299) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_299_a3 :
    check data04 dataPacked04 299 (Count.a3 299) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_299_b4 :
    check data04 dataPacked04 299 (Count.b4 299) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_299_b3 :
    check data04 dataPacked04 299 (Count.b3 299) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_299_c4 :
    check data04 dataPacked04 299 (Count.c4 299) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_299_c3 :
    check data04 dataPacked04 299 (Count.c3 299) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_299 : Retained data04 dataPacked04 false 299 := by
  refine accept mean04_299_a4 ?_
  refine accept mean04_299_a3 ?_
  refine accept mean04_299_b4 ?_
  refine accept mean04_299_b3 ?_
  refine accept mean04_299_c4 ?_
  refine accept mean04_299_c3 ?_
  simp

private theorem mean04_300_a4 :
    check data04 dataPacked04 300 (Count.a4 300) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_300_b4 :
    check data04 dataPacked04 300 (Count.b4 300) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_300_c4 :
    check data04 dataPacked04 300 (Count.c4 300) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_300 : Retained data04 dataPacked04 false 300 := by
  refine accept mean04_300_a4 ?_
  refine accept mean04_300_b4 ?_
  refine accept mean04_300_c4 ?_
  simp

theorem coveredE04V296 : RetainedSegment data04 dataPacked04 false 296 5 :=
  (RetainedSegment.join 296 2 3
    (RetainedSegment.join 296 1 1
    (RetainedSegment.single mean04_296)
    (RetainedSegment.single mean04_297))
    (RetainedSegment.join 298 1 2
    (RetainedSegment.single mean04_298)
    (RetainedSegment.join 299 1 1
    (RetainedSegment.single mean04_299)
    (RetainedSegment.single mean04_300))))

theorem spanE04V296 : Segment data04 dataPacked04 296 5 :=
  coveredE04V296.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE04V296
