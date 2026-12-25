import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData06

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean06_296_a4 : check data06 dataPacked06 296 (Count.a4 296) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_296_a3 : check data06 dataPacked06 296 (Count.a3 296) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_296_b4 : check data06 dataPacked06 296 (Count.b4 296) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_296_b3 : check data06 dataPacked06 296 (Count.b3 296) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_296 : core data06 dataPacked06 296 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_296_a4 ?_
  refine accept mean06_296_a3 ?_
  refine accept mean06_296_b4 ?_
  refine accept mean06_296_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_297_a4 : check data06 dataPacked06 297 (Count.a4 297) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_297_a3 : check data06 dataPacked06 297 (Count.a3 297) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_297_b4 : check data06 dataPacked06 297 (Count.b4 297) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_297_b3 : check data06 dataPacked06 297 (Count.b3 297) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_297 : core data06 dataPacked06 297 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_297_a4 ?_
  refine accept mean06_297_a3 ?_
  refine accept mean06_297_b4 ?_
  refine accept mean06_297_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_298_a4 : check data06 dataPacked06 298 (Count.a4 298) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_298_a3 : check data06 dataPacked06 298 (Count.a3 298) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_298_b4 : check data06 dataPacked06 298 (Count.b4 298) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_298_b3 : check data06 dataPacked06 298 (Count.b3 298) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_298 : core data06 dataPacked06 298 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_298_a4 ?_
  refine accept mean06_298_a3 ?_
  refine accept mean06_298_b4 ?_
  refine accept mean06_298_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_299_a4 : check data06 dataPacked06 299 (Count.a4 299) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_299_a3 : check data06 dataPacked06 299 (Count.a3 299) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_299_b4 : check data06 dataPacked06 299 (Count.b4 299) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_299_b3 : check data06 dataPacked06 299 (Count.b3 299) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_299 : core data06 dataPacked06 299 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_299_a4 ?_
  refine accept mean06_299_a3 ?_
  refine accept mean06_299_b4 ?_
  refine accept mean06_299_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_300_a4 : check data06 dataPacked06 300 (Count.a4 300) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_300_b4 : check data06 dataPacked06 300 (Count.b4 300) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_300 : core data06 dataPacked06 300 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_300_a4 ?_
  refine accept mean06_300_b4 ?_
  simp [Count.active, Count.c4, Nat.blt]

theorem spanE06V296 : Segment data06 dataPacked06 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean06_296)
  (single mean06_297))
  (join 298 1 2
  (single mean06_298)
  (join 299 1 1
  (single mean06_299)
  (single mean06_300))))

end Reservations.Exterior.CertKernel.Ultra
