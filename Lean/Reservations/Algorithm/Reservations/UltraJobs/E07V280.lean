import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData07

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean07_280_a4 : check data07 dataPacked07 280 (Count.a4 280) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_280_a3 : check data07 dataPacked07 280 (Count.a3 280) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_280_b4 : check data07 dataPacked07 280 (Count.b4 280) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_280_b3 : check data07 dataPacked07 280 (Count.b3 280) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_280 : core data07 dataPacked07 280 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_280_a4 ?_
  refine accept mean07_280_a3 ?_
  refine accept mean07_280_b4 ?_
  refine accept mean07_280_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean07_281_a4 : check data07 dataPacked07 281 (Count.a4 281) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_281_a3 : check data07 dataPacked07 281 (Count.a3 281) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_281_b4 : check data07 dataPacked07 281 (Count.b4 281) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_281_b3 : check data07 dataPacked07 281 (Count.b3 281) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_281 : core data07 dataPacked07 281 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_281_a4 ?_
  refine accept mean07_281_a3 ?_
  refine accept mean07_281_b4 ?_
  refine accept mean07_281_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean07_282_a4 : check data07 dataPacked07 282 (Count.a4 282) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_282_a3 : check data07 dataPacked07 282 (Count.a3 282) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_282_b4 : check data07 dataPacked07 282 (Count.b4 282) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_282_b3 : check data07 dataPacked07 282 (Count.b3 282) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_282 : core data07 dataPacked07 282 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_282_a4 ?_
  refine accept mean07_282_a3 ?_
  refine accept mean07_282_b4 ?_
  refine accept mean07_282_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean07_283_a4 : check data07 dataPacked07 283 (Count.a4 283) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_283_a3 : check data07 dataPacked07 283 (Count.a3 283) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_283_b4 : check data07 dataPacked07 283 (Count.b4 283) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_283_b3 : check data07 dataPacked07 283 (Count.b3 283) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_283 : core data07 dataPacked07 283 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_283_a4 ?_
  refine accept mean07_283_a3 ?_
  refine accept mean07_283_b4 ?_
  refine accept mean07_283_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean07_284_a4 : check data07 dataPacked07 284 (Count.a4 284) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_284_a3 : check data07 dataPacked07 284 (Count.a3 284) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_284_b4 : check data07 dataPacked07 284 (Count.b4 284) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_284_b3 : check data07 dataPacked07 284 (Count.b3 284) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_284 : core data07 dataPacked07 284 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_284_a4 ?_
  refine accept mean07_284_a3 ?_
  refine accept mean07_284_b4 ?_
  refine accept mean07_284_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean07_285_a4 : check data07 dataPacked07 285 (Count.a4 285) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_285_a3 : check data07 dataPacked07 285 (Count.a3 285) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_285_b4 : check data07 dataPacked07 285 (Count.b4 285) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_285_b3 : check data07 dataPacked07 285 (Count.b3 285) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_285 : core data07 dataPacked07 285 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_285_a4 ?_
  refine accept mean07_285_a3 ?_
  refine accept mean07_285_b4 ?_
  refine accept mean07_285_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean07_286_a4 : check data07 dataPacked07 286 (Count.a4 286) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_286_a3 : check data07 dataPacked07 286 (Count.a3 286) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_286_b4 : check data07 dataPacked07 286 (Count.b4 286) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_286_b3 : check data07 dataPacked07 286 (Count.b3 286) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_286 : core data07 dataPacked07 286 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_286_a4 ?_
  refine accept mean07_286_a3 ?_
  refine accept mean07_286_b4 ?_
  refine accept mean07_286_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean07_287_a4 : check data07 dataPacked07 287 (Count.a4 287) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_287_a3 : check data07 dataPacked07 287 (Count.a3 287) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_287_b4 : check data07 dataPacked07 287 (Count.b4 287) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_287_b3 : check data07 dataPacked07 287 (Count.b3 287) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_287 : core data07 dataPacked07 287 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_287_a4 ?_
  refine accept mean07_287_a3 ?_
  refine accept mean07_287_b4 ?_
  refine accept mean07_287_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE07V280 : Segment data07 dataPacked07 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean07_280)
  (single mean07_281))
  (join 282 1 1
  (single mean07_282)
  (single mean07_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean07_284)
  (single mean07_285))
  (join 286 1 1
  (single mean07_286)
  (single mean07_287))))

end Reservations.Exterior.CertKernel.Ultra
