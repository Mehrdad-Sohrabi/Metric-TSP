import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData08

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean08_232_a4 : check data08 dataPacked08 232 (Count.a4 232) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_232_a3 : check data08 dataPacked08 232 (Count.a3 232) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_232_b4 : check data08 dataPacked08 232 (Count.b4 232) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_232_b3 : check data08 dataPacked08 232 (Count.b3 232) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_232 : core data08 dataPacked08 232 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_232_a4 ?_
  refine accept mean08_232_a3 ?_
  refine accept mean08_232_b4 ?_
  refine accept mean08_232_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_233_a4 : check data08 dataPacked08 233 (Count.a4 233) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_233_a3 : check data08 dataPacked08 233 (Count.a3 233) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_233_b4 : check data08 dataPacked08 233 (Count.b4 233) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_233_b3 : check data08 dataPacked08 233 (Count.b3 233) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_233 : core data08 dataPacked08 233 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_233_a4 ?_
  refine accept mean08_233_a3 ?_
  refine accept mean08_233_b4 ?_
  refine accept mean08_233_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_234_a4 : check data08 dataPacked08 234 (Count.a4 234) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_234_a3 : check data08 dataPacked08 234 (Count.a3 234) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_234_b4 : check data08 dataPacked08 234 (Count.b4 234) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_234_b3 : check data08 dataPacked08 234 (Count.b3 234) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_234 : core data08 dataPacked08 234 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_234_a4 ?_
  refine accept mean08_234_a3 ?_
  refine accept mean08_234_b4 ?_
  refine accept mean08_234_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_235_a4 : check data08 dataPacked08 235 (Count.a4 235) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_235_a3 : check data08 dataPacked08 235 (Count.a3 235) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_235_b4 : check data08 dataPacked08 235 (Count.b4 235) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_235_b3 : check data08 dataPacked08 235 (Count.b3 235) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_235 : core data08 dataPacked08 235 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_235_a4 ?_
  refine accept mean08_235_a3 ?_
  refine accept mean08_235_b4 ?_
  refine accept mean08_235_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_236_a4 : check data08 dataPacked08 236 (Count.a4 236) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_236_a3 : check data08 dataPacked08 236 (Count.a3 236) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_236_b4 : check data08 dataPacked08 236 (Count.b4 236) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_236_b3 : check data08 dataPacked08 236 (Count.b3 236) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_236 : core data08 dataPacked08 236 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_236_a4 ?_
  refine accept mean08_236_a3 ?_
  refine accept mean08_236_b4 ?_
  refine accept mean08_236_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_237_a4 : check data08 dataPacked08 237 (Count.a4 237) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_237_a3 : check data08 dataPacked08 237 (Count.a3 237) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_237_b4 : check data08 dataPacked08 237 (Count.b4 237) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_237_b3 : check data08 dataPacked08 237 (Count.b3 237) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_237 : core data08 dataPacked08 237 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_237_a4 ?_
  refine accept mean08_237_a3 ?_
  refine accept mean08_237_b4 ?_
  refine accept mean08_237_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_238_a4 : check data08 dataPacked08 238 (Count.a4 238) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_238_a3 : check data08 dataPacked08 238 (Count.a3 238) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_238_b4 : check data08 dataPacked08 238 (Count.b4 238) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_238_b3 : check data08 dataPacked08 238 (Count.b3 238) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_238 : core data08 dataPacked08 238 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_238_a4 ?_
  refine accept mean08_238_a3 ?_
  refine accept mean08_238_b4 ?_
  refine accept mean08_238_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean08_239_a4 : check data08 dataPacked08 239 (Count.a4 239) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_239_a3 : check data08 dataPacked08 239 (Count.a3 239) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_239_b4 : check data08 dataPacked08 239 (Count.b4 239) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_239_b3 : check data08 dataPacked08 239 (Count.b3 239) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_239 : core data08 dataPacked08 239 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_239_a4 ?_
  refine accept mean08_239_a3 ?_
  refine accept mean08_239_b4 ?_
  refine accept mean08_239_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE08V232 : Segment data08 dataPacked08 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean08_232)
  (single mean08_233))
  (join 234 1 1
  (single mean08_234)
  (single mean08_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean08_236)
  (single mean08_237))
  (join 238 1 1
  (single mean08_238)
  (single mean08_239))))

end Reservations.Exterior.CertKernel.Ultra
