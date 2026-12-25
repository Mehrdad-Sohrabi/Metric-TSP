import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData03

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean03_280_a4 : check data03 dataPacked03 280 (Count.a4 280) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_280_a3 : check data03 dataPacked03 280 (Count.a3 280) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_280_b4 : check data03 dataPacked03 280 (Count.b4 280) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_280_b3 : check data03 dataPacked03 280 (Count.b3 280) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_280 : core data03 dataPacked03 280 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_280_a4 ?_
  refine accept mean03_280_a3 ?_
  refine accept mean03_280_b4 ?_
  refine accept mean03_280_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_281_a4 : check data03 dataPacked03 281 (Count.a4 281) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_281_a3 : check data03 dataPacked03 281 (Count.a3 281) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_281_b4 : check data03 dataPacked03 281 (Count.b4 281) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_281_b3 : check data03 dataPacked03 281 (Count.b3 281) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_281 : core data03 dataPacked03 281 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_281_a4 ?_
  refine accept mean03_281_a3 ?_
  refine accept mean03_281_b4 ?_
  refine accept mean03_281_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_282_a4 : check data03 dataPacked03 282 (Count.a4 282) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_282_a3 : check data03 dataPacked03 282 (Count.a3 282) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_282_b4 : check data03 dataPacked03 282 (Count.b4 282) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_282_b3 : check data03 dataPacked03 282 (Count.b3 282) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_282 : core data03 dataPacked03 282 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_282_a4 ?_
  refine accept mean03_282_a3 ?_
  refine accept mean03_282_b4 ?_
  refine accept mean03_282_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_283_a4 : check data03 dataPacked03 283 (Count.a4 283) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_283_a3 : check data03 dataPacked03 283 (Count.a3 283) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_283_b4 : check data03 dataPacked03 283 (Count.b4 283) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_283_b3 : check data03 dataPacked03 283 (Count.b3 283) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_283 : core data03 dataPacked03 283 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_283_a4 ?_
  refine accept mean03_283_a3 ?_
  refine accept mean03_283_b4 ?_
  refine accept mean03_283_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_284_a4 : check data03 dataPacked03 284 (Count.a4 284) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_284_a3 : check data03 dataPacked03 284 (Count.a3 284) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_284_b4 : check data03 dataPacked03 284 (Count.b4 284) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_284_b3 : check data03 dataPacked03 284 (Count.b3 284) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_284 : core data03 dataPacked03 284 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_284_a4 ?_
  refine accept mean03_284_a3 ?_
  refine accept mean03_284_b4 ?_
  refine accept mean03_284_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_285_a4 : check data03 dataPacked03 285 (Count.a4 285) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_285_a3 : check data03 dataPacked03 285 (Count.a3 285) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_285_b4 : check data03 dataPacked03 285 (Count.b4 285) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_285_b3 : check data03 dataPacked03 285 (Count.b3 285) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_285 : core data03 dataPacked03 285 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_285_a4 ?_
  refine accept mean03_285_a3 ?_
  refine accept mean03_285_b4 ?_
  refine accept mean03_285_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_286_a4 : check data03 dataPacked03 286 (Count.a4 286) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_286_a3 : check data03 dataPacked03 286 (Count.a3 286) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_286_b4 : check data03 dataPacked03 286 (Count.b4 286) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_286_b3 : check data03 dataPacked03 286 (Count.b3 286) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_286 : core data03 dataPacked03 286 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_286_a4 ?_
  refine accept mean03_286_a3 ?_
  refine accept mean03_286_b4 ?_
  refine accept mean03_286_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_287_a4 : check data03 dataPacked03 287 (Count.a4 287) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_287_a3 : check data03 dataPacked03 287 (Count.a3 287) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_287_b4 : check data03 dataPacked03 287 (Count.b4 287) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_287_b3 : check data03 dataPacked03 287 (Count.b3 287) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_287 : core data03 dataPacked03 287 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_287_a4 ?_
  refine accept mean03_287_a3 ?_
  refine accept mean03_287_b4 ?_
  refine accept mean03_287_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE03V280 : Segment data03 dataPacked03 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean03_280)
  (single mean03_281))
  (join 282 1 1
  (single mean03_282)
  (single mean03_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean03_284)
  (single mean03_285))
  (join 286 1 1
  (single mean03_286)
  (single mean03_287))))

end Reservations.Exterior.CertKernel.Ultra
