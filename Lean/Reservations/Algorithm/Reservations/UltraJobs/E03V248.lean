import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData03

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean03_248_a4 : check data03 dataPacked03 248 (Count.a4 248) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_248_a3 : check data03 dataPacked03 248 (Count.a3 248) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_248_b4 : check data03 dataPacked03 248 (Count.b4 248) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_248_b3 : check data03 dataPacked03 248 (Count.b3 248) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_248 : core data03 dataPacked03 248 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_248_a4 ?_
  refine accept mean03_248_a3 ?_
  refine accept mean03_248_b4 ?_
  refine accept mean03_248_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_249_a4 : check data03 dataPacked03 249 (Count.a4 249) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_249_a3 : check data03 dataPacked03 249 (Count.a3 249) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_249_b4 : check data03 dataPacked03 249 (Count.b4 249) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_249_b3 : check data03 dataPacked03 249 (Count.b3 249) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_249 : core data03 dataPacked03 249 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_249_a4 ?_
  refine accept mean03_249_a3 ?_
  refine accept mean03_249_b4 ?_
  refine accept mean03_249_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_250_a4 : check data03 dataPacked03 250 (Count.a4 250) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_250_a3 : check data03 dataPacked03 250 (Count.a3 250) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_250_b4 : check data03 dataPacked03 250 (Count.b4 250) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_250_b3 : check data03 dataPacked03 250 (Count.b3 250) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_250 : core data03 dataPacked03 250 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_250_a4 ?_
  refine accept mean03_250_a3 ?_
  refine accept mean03_250_b4 ?_
  refine accept mean03_250_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_251_a4 : check data03 dataPacked03 251 (Count.a4 251) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_251_a3 : check data03 dataPacked03 251 (Count.a3 251) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_251_b4 : check data03 dataPacked03 251 (Count.b4 251) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_251_b3 : check data03 dataPacked03 251 (Count.b3 251) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_251 : core data03 dataPacked03 251 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_251_a4 ?_
  refine accept mean03_251_a3 ?_
  refine accept mean03_251_b4 ?_
  refine accept mean03_251_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_252_a4 : check data03 dataPacked03 252 (Count.a4 252) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_252_a3 : check data03 dataPacked03 252 (Count.a3 252) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_252_b4 : check data03 dataPacked03 252 (Count.b4 252) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_252_b3 : check data03 dataPacked03 252 (Count.b3 252) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_252 : core data03 dataPacked03 252 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_252_a4 ?_
  refine accept mean03_252_a3 ?_
  refine accept mean03_252_b4 ?_
  refine accept mean03_252_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_253_a4 : check data03 dataPacked03 253 (Count.a4 253) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_253_a3 : check data03 dataPacked03 253 (Count.a3 253) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_253_b4 : check data03 dataPacked03 253 (Count.b4 253) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_253_b3 : check data03 dataPacked03 253 (Count.b3 253) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_253 : core data03 dataPacked03 253 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_253_a4 ?_
  refine accept mean03_253_a3 ?_
  refine accept mean03_253_b4 ?_
  refine accept mean03_253_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_254_a4 : check data03 dataPacked03 254 (Count.a4 254) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_254_a3 : check data03 dataPacked03 254 (Count.a3 254) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_254_b4 : check data03 dataPacked03 254 (Count.b4 254) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_254_b3 : check data03 dataPacked03 254 (Count.b3 254) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_254 : core data03 dataPacked03 254 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_254_a4 ?_
  refine accept mean03_254_a3 ?_
  refine accept mean03_254_b4 ?_
  refine accept mean03_254_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_255_a4 : check data03 dataPacked03 255 (Count.a4 255) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_255_a3 : check data03 dataPacked03 255 (Count.a3 255) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_255_b4 : check data03 dataPacked03 255 (Count.b4 255) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_255_b3 : check data03 dataPacked03 255 (Count.b3 255) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_255 : core data03 dataPacked03 255 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_255_a4 ?_
  refine accept mean03_255_a3 ?_
  refine accept mean03_255_b4 ?_
  refine accept mean03_255_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE03V248 : Segment data03 dataPacked03 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean03_248)
  (single mean03_249))
  (join 250 1 1
  (single mean03_250)
  (single mean03_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean03_252)
  (single mean03_253))
  (join 254 1 1
  (single mean03_254)
  (single mean03_255))))

end Reservations.Exterior.CertKernel.Ultra
