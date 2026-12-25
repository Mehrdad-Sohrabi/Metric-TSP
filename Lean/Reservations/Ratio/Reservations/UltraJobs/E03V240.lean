import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData03

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean03_240_a4 : check data03 dataPacked03 240 (Count.a4 240) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_240_a3 : check data03 dataPacked03 240 (Count.a3 240) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_240_b4 : check data03 dataPacked03 240 (Count.b4 240) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_240_b3 : check data03 dataPacked03 240 (Count.b3 240) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_240 : core data03 dataPacked03 240 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_240_a4 ?_
  refine accept mean03_240_a3 ?_
  refine accept mean03_240_b4 ?_
  refine accept mean03_240_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_241_a4 : check data03 dataPacked03 241 (Count.a4 241) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_241_a3 : check data03 dataPacked03 241 (Count.a3 241) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_241_b4 : check data03 dataPacked03 241 (Count.b4 241) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_241_b3 : check data03 dataPacked03 241 (Count.b3 241) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_241 : core data03 dataPacked03 241 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_241_a4 ?_
  refine accept mean03_241_a3 ?_
  refine accept mean03_241_b4 ?_
  refine accept mean03_241_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_242_a4 : check data03 dataPacked03 242 (Count.a4 242) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_242_a3 : check data03 dataPacked03 242 (Count.a3 242) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_242_b4 : check data03 dataPacked03 242 (Count.b4 242) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_242_b3 : check data03 dataPacked03 242 (Count.b3 242) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_242 : core data03 dataPacked03 242 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_242_a4 ?_
  refine accept mean03_242_a3 ?_
  refine accept mean03_242_b4 ?_
  refine accept mean03_242_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_243_a4 : check data03 dataPacked03 243 (Count.a4 243) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_243_a3 : check data03 dataPacked03 243 (Count.a3 243) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_243_b4 : check data03 dataPacked03 243 (Count.b4 243) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_243_b3 : check data03 dataPacked03 243 (Count.b3 243) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_243 : core data03 dataPacked03 243 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_243_a4 ?_
  refine accept mean03_243_a3 ?_
  refine accept mean03_243_b4 ?_
  refine accept mean03_243_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_244_a4 : check data03 dataPacked03 244 (Count.a4 244) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_244_a3 : check data03 dataPacked03 244 (Count.a3 244) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_244_b4 : check data03 dataPacked03 244 (Count.b4 244) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_244_b3 : check data03 dataPacked03 244 (Count.b3 244) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_244 : core data03 dataPacked03 244 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_244_a4 ?_
  refine accept mean03_244_a3 ?_
  refine accept mean03_244_b4 ?_
  refine accept mean03_244_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_245_a4 : check data03 dataPacked03 245 (Count.a4 245) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_245_a3 : check data03 dataPacked03 245 (Count.a3 245) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_245_b4 : check data03 dataPacked03 245 (Count.b4 245) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_245_b3 : check data03 dataPacked03 245 (Count.b3 245) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_245 : core data03 dataPacked03 245 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_245_a4 ?_
  refine accept mean03_245_a3 ?_
  refine accept mean03_245_b4 ?_
  refine accept mean03_245_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_246_a4 : check data03 dataPacked03 246 (Count.a4 246) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_246_a3 : check data03 dataPacked03 246 (Count.a3 246) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_246_b4 : check data03 dataPacked03 246 (Count.b4 246) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_246_b3 : check data03 dataPacked03 246 (Count.b3 246) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_246 : core data03 dataPacked03 246 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_246_a4 ?_
  refine accept mean03_246_a3 ?_
  refine accept mean03_246_b4 ?_
  refine accept mean03_246_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_247_a4 : check data03 dataPacked03 247 (Count.a4 247) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_247_a3 : check data03 dataPacked03 247 (Count.a3 247) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_247_b4 : check data03 dataPacked03 247 (Count.b4 247) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_247_b3 : check data03 dataPacked03 247 (Count.b3 247) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_247 : core data03 dataPacked03 247 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_247_a4 ?_
  refine accept mean03_247_a3 ?_
  refine accept mean03_247_b4 ?_
  refine accept mean03_247_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE03V240 : Segment data03 dataPacked03 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean03_240)
  (single mean03_241))
  (join 242 1 1
  (single mean03_242)
  (single mean03_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean03_244)
  (single mean03_245))
  (join 246 1 1
  (single mean03_246)
  (single mean03_247))))

end Reservations.Exterior.CertKernel.Ultra
