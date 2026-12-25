import Reservations.CloudPackedCoverage
import Reservations.UltraData03

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean03_296_a4 :
    check data03 dataPacked03 296 (Count.a4 296) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_296_d3 :
    check data03 dataPacked03 296 (Count.d3) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_296_d4 :
    check data03 dataPacked03 296 (Count.d4) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_296_d5 :
    check data03 dataPacked03 296 (Count.d5) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_296_a3 :
    check data03 dataPacked03 296 (Count.a3 296) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_296_b4 :
    check data03 dataPacked03 296 (Count.b4 296) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_296_b3 :
    check data03 dataPacked03 296 (Count.b3 296) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_296_c4 :
    check data03 dataPacked03 296 (Count.c4 296) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_296_c3 :
    check data03 dataPacked03 296 (Count.c3 296) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_296 : Retained data03 dataPacked03 true 296 := by
  refine accept mean03_296_a4 ?_
  refine accept mean03_296_d3 ?_
  refine accept mean03_296_d4 ?_
  refine accept mean03_296_d5 ?_
  refine accept mean03_296_a3 ?_
  refine accept mean03_296_b4 ?_
  refine accept mean03_296_b3 ?_
  refine accept mean03_296_c4 ?_
  refine accept mean03_296_c3 ?_
  simp

private theorem mean03_297_a4 :
    check data03 dataPacked03 297 (Count.a4 297) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_297_d3 :
    check data03 dataPacked03 297 (Count.d3) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_297_d4 :
    check data03 dataPacked03 297 (Count.d4) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_297_d5 :
    check data03 dataPacked03 297 (Count.d5) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_297_a3 :
    check data03 dataPacked03 297 (Count.a3 297) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_297_b4 :
    check data03 dataPacked03 297 (Count.b4 297) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_297_b3 :
    check data03 dataPacked03 297 (Count.b3 297) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_297_c4 :
    check data03 dataPacked03 297 (Count.c4 297) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_297_c3 :
    check data03 dataPacked03 297 (Count.c3 297) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_297 : Retained data03 dataPacked03 true 297 := by
  refine accept mean03_297_a4 ?_
  refine accept mean03_297_d3 ?_
  refine accept mean03_297_d4 ?_
  refine accept mean03_297_d5 ?_
  refine accept mean03_297_a3 ?_
  refine accept mean03_297_b4 ?_
  refine accept mean03_297_b3 ?_
  refine accept mean03_297_c4 ?_
  refine accept mean03_297_c3 ?_
  simp

private theorem mean03_298_a4 :
    check data03 dataPacked03 298 (Count.a4 298) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_298_d3 :
    check data03 dataPacked03 298 (Count.d3) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_298_d4 :
    check data03 dataPacked03 298 (Count.d4) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_298_d5 :
    check data03 dataPacked03 298 (Count.d5) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_298_a3 :
    check data03 dataPacked03 298 (Count.a3 298) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_298_b4 :
    check data03 dataPacked03 298 (Count.b4 298) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_298_b3 :
    check data03 dataPacked03 298 (Count.b3 298) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_298_c4 :
    check data03 dataPacked03 298 (Count.c4 298) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_298_c3 :
    check data03 dataPacked03 298 (Count.c3 298) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_298 : Retained data03 dataPacked03 true 298 := by
  refine accept mean03_298_a4 ?_
  refine accept mean03_298_d3 ?_
  refine accept mean03_298_d4 ?_
  refine accept mean03_298_d5 ?_
  refine accept mean03_298_a3 ?_
  refine accept mean03_298_b4 ?_
  refine accept mean03_298_b3 ?_
  refine accept mean03_298_c4 ?_
  refine accept mean03_298_c3 ?_
  simp

private theorem mean03_299_a4 :
    check data03 dataPacked03 299 (Count.a4 299) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_299_d3 :
    check data03 dataPacked03 299 (Count.d3) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_299_d4 :
    check data03 dataPacked03 299 (Count.d4) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_299_d5 :
    check data03 dataPacked03 299 (Count.d5) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_299_a3 :
    check data03 dataPacked03 299 (Count.a3 299) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_299_b4 :
    check data03 dataPacked03 299 (Count.b4 299) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_299_b3 :
    check data03 dataPacked03 299 (Count.b3 299) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_299_c4 :
    check data03 dataPacked03 299 (Count.c4 299) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_299_c3 :
    check data03 dataPacked03 299 (Count.c3 299) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_299 : Retained data03 dataPacked03 true 299 := by
  refine accept mean03_299_a4 ?_
  refine accept mean03_299_d3 ?_
  refine accept mean03_299_d4 ?_
  refine accept mean03_299_d5 ?_
  refine accept mean03_299_a3 ?_
  refine accept mean03_299_b4 ?_
  refine accept mean03_299_b3 ?_
  refine accept mean03_299_c4 ?_
  refine accept mean03_299_c3 ?_
  simp

private theorem mean03_300_a4 :
    check data03 dataPacked03 300 (Count.a4 300) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_300_d3 :
    check data03 dataPacked03 300 (Count.d3) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_300_d4 :
    check data03 dataPacked03 300 (Count.d4) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_300_d5 :
    check data03 dataPacked03 300 (Count.d5) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_300_b4 :
    check data03 dataPacked03 300 (Count.b4 300) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_300_c4 :
    check data03 dataPacked03 300 (Count.c4 300) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_300 : Retained data03 dataPacked03 true 300 := by
  refine accept mean03_300_a4 ?_
  refine accept mean03_300_d3 ?_
  refine accept mean03_300_d4 ?_
  refine accept mean03_300_d5 ?_
  refine accept mean03_300_b4 ?_
  refine accept mean03_300_c4 ?_
  simp

theorem coveredE03V296 : RetainedSegment data03 dataPacked03 true 296 5 :=
  (RetainedSegment.join 296 2 3
    (RetainedSegment.join 296 1 1
    (RetainedSegment.single mean03_296)
    (RetainedSegment.single mean03_297))
    (RetainedSegment.join 298 1 2
    (RetainedSegment.single mean03_298)
    (RetainedSegment.join 299 1 1
    (RetainedSegment.single mean03_299)
    (RetainedSegment.single mean03_300))))

theorem spanE03V296 : Segment data03 dataPacked03 296 5 :=
  coveredE03V296.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE03V296
