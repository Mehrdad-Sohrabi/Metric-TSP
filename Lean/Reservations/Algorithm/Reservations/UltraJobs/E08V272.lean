import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData08

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean08_272_a4 : check data08 dataPacked08 272 (Count.a4 272) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_272_a3 : check data08 dataPacked08 272 (Count.a3 272) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_272_b4 : check data08 dataPacked08 272 (Count.b4 272) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_272_b3 : check data08 dataPacked08 272 (Count.b3 272) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_272 : core data08 dataPacked08 272 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_272_a4 ?_
  refine accept mean08_272_a3 ?_
  refine accept mean08_272_b4 ?_
  refine accept mean08_272_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_273_a4 : check data08 dataPacked08 273 (Count.a4 273) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_273_a3 : check data08 dataPacked08 273 (Count.a3 273) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_273_b4 : check data08 dataPacked08 273 (Count.b4 273) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_273_b3 : check data08 dataPacked08 273 (Count.b3 273) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_273 : core data08 dataPacked08 273 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_273_a4 ?_
  refine accept mean08_273_a3 ?_
  refine accept mean08_273_b4 ?_
  refine accept mean08_273_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_274_a4 : check data08 dataPacked08 274 (Count.a4 274) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_274_a3 : check data08 dataPacked08 274 (Count.a3 274) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_274_b4 : check data08 dataPacked08 274 (Count.b4 274) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_274_b3 : check data08 dataPacked08 274 (Count.b3 274) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_274 : core data08 dataPacked08 274 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_274_a4 ?_
  refine accept mean08_274_a3 ?_
  refine accept mean08_274_b4 ?_
  refine accept mean08_274_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_275_a4 : check data08 dataPacked08 275 (Count.a4 275) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_275_a3 : check data08 dataPacked08 275 (Count.a3 275) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_275_b4 : check data08 dataPacked08 275 (Count.b4 275) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_275_b3 : check data08 dataPacked08 275 (Count.b3 275) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_275 : core data08 dataPacked08 275 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_275_a4 ?_
  refine accept mean08_275_a3 ?_
  refine accept mean08_275_b4 ?_
  refine accept mean08_275_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_276_a4 : check data08 dataPacked08 276 (Count.a4 276) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_276_a3 : check data08 dataPacked08 276 (Count.a3 276) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_276_b4 : check data08 dataPacked08 276 (Count.b4 276) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_276_b3 : check data08 dataPacked08 276 (Count.b3 276) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_276 : core data08 dataPacked08 276 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_276_a4 ?_
  refine accept mean08_276_a3 ?_
  refine accept mean08_276_b4 ?_
  refine accept mean08_276_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_277_a4 : check data08 dataPacked08 277 (Count.a4 277) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_277_a3 : check data08 dataPacked08 277 (Count.a3 277) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_277_b4 : check data08 dataPacked08 277 (Count.b4 277) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_277_b3 : check data08 dataPacked08 277 (Count.b3 277) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_277 : core data08 dataPacked08 277 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_277_a4 ?_
  refine accept mean08_277_a3 ?_
  refine accept mean08_277_b4 ?_
  refine accept mean08_277_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_278_a4 : check data08 dataPacked08 278 (Count.a4 278) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_278_a3 : check data08 dataPacked08 278 (Count.a3 278) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_278_b4 : check data08 dataPacked08 278 (Count.b4 278) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_278_b3 : check data08 dataPacked08 278 (Count.b3 278) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_278 : core data08 dataPacked08 278 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_278_a4 ?_
  refine accept mean08_278_a3 ?_
  refine accept mean08_278_b4 ?_
  refine accept mean08_278_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_279_a4 : check data08 dataPacked08 279 (Count.a4 279) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_279_a3 : check data08 dataPacked08 279 (Count.a3 279) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_279_b4 : check data08 dataPacked08 279 (Count.b4 279) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_279_b3 : check data08 dataPacked08 279 (Count.b3 279) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_279 : core data08 dataPacked08 279 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_279_a4 ?_
  refine accept mean08_279_a3 ?_
  refine accept mean08_279_b4 ?_
  refine accept mean08_279_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE08V272 : Segment data08 dataPacked08 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean08_272)
  (single mean08_273))
  (join 274 1 1
  (single mean08_274)
  (single mean08_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean08_276)
  (single mean08_277))
  (join 278 1 1
  (single mean08_278)
  (single mean08_279))))

end Reservations.Exterior.CertKernel.Ultra
