import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData06

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean06_280_a4 : check data06 dataPacked06 280 (Count.a4 280) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_280_a3 : check data06 dataPacked06 280 (Count.a3 280) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_280_b4 : check data06 dataPacked06 280 (Count.b4 280) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_280_b3 : check data06 dataPacked06 280 (Count.b3 280) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_280 : core data06 dataPacked06 280 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_280_a4 ?_
  refine accept mean06_280_a3 ?_
  refine accept mean06_280_b4 ?_
  refine accept mean06_280_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_281_a4 : check data06 dataPacked06 281 (Count.a4 281) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_281_a3 : check data06 dataPacked06 281 (Count.a3 281) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_281_b4 : check data06 dataPacked06 281 (Count.b4 281) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_281_b3 : check data06 dataPacked06 281 (Count.b3 281) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_281 : core data06 dataPacked06 281 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_281_a4 ?_
  refine accept mean06_281_a3 ?_
  refine accept mean06_281_b4 ?_
  refine accept mean06_281_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_282_a4 : check data06 dataPacked06 282 (Count.a4 282) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_282_a3 : check data06 dataPacked06 282 (Count.a3 282) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_282_b4 : check data06 dataPacked06 282 (Count.b4 282) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_282_b3 : check data06 dataPacked06 282 (Count.b3 282) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_282 : core data06 dataPacked06 282 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_282_a4 ?_
  refine accept mean06_282_a3 ?_
  refine accept mean06_282_b4 ?_
  refine accept mean06_282_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_283_a4 : check data06 dataPacked06 283 (Count.a4 283) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_283_a3 : check data06 dataPacked06 283 (Count.a3 283) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_283_b4 : check data06 dataPacked06 283 (Count.b4 283) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_283_b3 : check data06 dataPacked06 283 (Count.b3 283) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_283 : core data06 dataPacked06 283 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_283_a4 ?_
  refine accept mean06_283_a3 ?_
  refine accept mean06_283_b4 ?_
  refine accept mean06_283_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_284_a4 : check data06 dataPacked06 284 (Count.a4 284) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_284_a3 : check data06 dataPacked06 284 (Count.a3 284) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_284_b4 : check data06 dataPacked06 284 (Count.b4 284) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_284_b3 : check data06 dataPacked06 284 (Count.b3 284) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_284 : core data06 dataPacked06 284 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_284_a4 ?_
  refine accept mean06_284_a3 ?_
  refine accept mean06_284_b4 ?_
  refine accept mean06_284_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_285_a4 : check data06 dataPacked06 285 (Count.a4 285) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_285_a3 : check data06 dataPacked06 285 (Count.a3 285) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_285_b4 : check data06 dataPacked06 285 (Count.b4 285) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_285_b3 : check data06 dataPacked06 285 (Count.b3 285) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_285 : core data06 dataPacked06 285 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_285_a4 ?_
  refine accept mean06_285_a3 ?_
  refine accept mean06_285_b4 ?_
  refine accept mean06_285_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_286_a4 : check data06 dataPacked06 286 (Count.a4 286) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_286_a3 : check data06 dataPacked06 286 (Count.a3 286) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_286_b4 : check data06 dataPacked06 286 (Count.b4 286) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_286_b3 : check data06 dataPacked06 286 (Count.b3 286) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_286 : core data06 dataPacked06 286 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_286_a4 ?_
  refine accept mean06_286_a3 ?_
  refine accept mean06_286_b4 ?_
  refine accept mean06_286_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_287_a4 : check data06 dataPacked06 287 (Count.a4 287) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_287_a3 : check data06 dataPacked06 287 (Count.a3 287) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_287_b4 : check data06 dataPacked06 287 (Count.b4 287) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_287_b3 : check data06 dataPacked06 287 (Count.b3 287) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_287 : core data06 dataPacked06 287 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_287_a4 ?_
  refine accept mean06_287_a3 ?_
  refine accept mean06_287_b4 ?_
  refine accept mean06_287_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE06V280 : Segment data06 dataPacked06 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean06_280)
  (single mean06_281))
  (join 282 1 1
  (single mean06_282)
  (single mean06_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean06_284)
  (single mean06_285))
  (join 286 1 1
  (single mean06_286)
  (single mean06_287))))

end Reservations.Exterior.CertKernel.Ultra
