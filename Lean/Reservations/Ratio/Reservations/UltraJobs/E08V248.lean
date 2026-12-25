import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData08

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean08_248_a4 : check data08 dataPacked08 248 (Count.a4 248) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_248_a3 : check data08 dataPacked08 248 (Count.a3 248) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_248_b4 : check data08 dataPacked08 248 (Count.b4 248) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_248_b3 : check data08 dataPacked08 248 (Count.b3 248) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_248 : core data08 dataPacked08 248 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_248_a4 ?_
  refine accept mean08_248_a3 ?_
  refine accept mean08_248_b4 ?_
  refine accept mean08_248_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_249_a4 : check data08 dataPacked08 249 (Count.a4 249) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_249_a3 : check data08 dataPacked08 249 (Count.a3 249) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_249_b4 : check data08 dataPacked08 249 (Count.b4 249) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_249_b3 : check data08 dataPacked08 249 (Count.b3 249) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_249 : core data08 dataPacked08 249 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_249_a4 ?_
  refine accept mean08_249_a3 ?_
  refine accept mean08_249_b4 ?_
  refine accept mean08_249_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_250_a4 : check data08 dataPacked08 250 (Count.a4 250) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_250_a3 : check data08 dataPacked08 250 (Count.a3 250) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_250_b4 : check data08 dataPacked08 250 (Count.b4 250) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_250_b3 : check data08 dataPacked08 250 (Count.b3 250) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_250 : core data08 dataPacked08 250 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_250_a4 ?_
  refine accept mean08_250_a3 ?_
  refine accept mean08_250_b4 ?_
  refine accept mean08_250_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_251_a4 : check data08 dataPacked08 251 (Count.a4 251) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_251_a3 : check data08 dataPacked08 251 (Count.a3 251) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_251_b4 : check data08 dataPacked08 251 (Count.b4 251) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_251_b3 : check data08 dataPacked08 251 (Count.b3 251) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_251 : core data08 dataPacked08 251 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_251_a4 ?_
  refine accept mean08_251_a3 ?_
  refine accept mean08_251_b4 ?_
  refine accept mean08_251_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_252_a4 : check data08 dataPacked08 252 (Count.a4 252) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_252_a3 : check data08 dataPacked08 252 (Count.a3 252) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_252_b4 : check data08 dataPacked08 252 (Count.b4 252) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_252_b3 : check data08 dataPacked08 252 (Count.b3 252) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_252 : core data08 dataPacked08 252 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_252_a4 ?_
  refine accept mean08_252_a3 ?_
  refine accept mean08_252_b4 ?_
  refine accept mean08_252_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_253_a4 : check data08 dataPacked08 253 (Count.a4 253) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_253_a3 : check data08 dataPacked08 253 (Count.a3 253) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_253_b4 : check data08 dataPacked08 253 (Count.b4 253) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_253_b3 : check data08 dataPacked08 253 (Count.b3 253) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_253 : core data08 dataPacked08 253 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_253_a4 ?_
  refine accept mean08_253_a3 ?_
  refine accept mean08_253_b4 ?_
  refine accept mean08_253_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_254_a4 : check data08 dataPacked08 254 (Count.a4 254) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_254_a3 : check data08 dataPacked08 254 (Count.a3 254) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_254_b4 : check data08 dataPacked08 254 (Count.b4 254) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_254_b3 : check data08 dataPacked08 254 (Count.b3 254) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_254 : core data08 dataPacked08 254 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_254_a4 ?_
  refine accept mean08_254_a3 ?_
  refine accept mean08_254_b4 ?_
  refine accept mean08_254_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_255_a4 : check data08 dataPacked08 255 (Count.a4 255) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_255_a3 : check data08 dataPacked08 255 (Count.a3 255) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_255_b4 : check data08 dataPacked08 255 (Count.b4 255) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_255_b3 : check data08 dataPacked08 255 (Count.b3 255) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_255 : core data08 dataPacked08 255 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_255_a4 ?_
  refine accept mean08_255_a3 ?_
  refine accept mean08_255_b4 ?_
  refine accept mean08_255_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE08V248 : Segment data08 dataPacked08 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean08_248)
  (single mean08_249))
  (join 250 1 1
  (single mean08_250)
  (single mean08_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean08_252)
  (single mean08_253))
  (join 254 1 1
  (single mean08_254)
  (single mean08_255))))

end Reservations.Exterior.CertKernel.Ultra
