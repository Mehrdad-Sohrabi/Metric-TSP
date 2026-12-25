import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData03

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean03_264_a4 : check data03 dataPacked03 264 (Count.a4 264) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_264_a3 : check data03 dataPacked03 264 (Count.a3 264) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_264_b4 : check data03 dataPacked03 264 (Count.b4 264) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_264_b3 : check data03 dataPacked03 264 (Count.b3 264) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_264 : core data03 dataPacked03 264 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_264_a4 ?_
  refine accept mean03_264_a3 ?_
  refine accept mean03_264_b4 ?_
  refine accept mean03_264_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_265_a4 : check data03 dataPacked03 265 (Count.a4 265) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_265_a3 : check data03 dataPacked03 265 (Count.a3 265) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_265_b4 : check data03 dataPacked03 265 (Count.b4 265) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_265_b3 : check data03 dataPacked03 265 (Count.b3 265) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_265 : core data03 dataPacked03 265 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_265_a4 ?_
  refine accept mean03_265_a3 ?_
  refine accept mean03_265_b4 ?_
  refine accept mean03_265_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_266_a4 : check data03 dataPacked03 266 (Count.a4 266) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_266_a3 : check data03 dataPacked03 266 (Count.a3 266) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_266_b4 : check data03 dataPacked03 266 (Count.b4 266) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_266_b3 : check data03 dataPacked03 266 (Count.b3 266) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_266 : core data03 dataPacked03 266 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_266_a4 ?_
  refine accept mean03_266_a3 ?_
  refine accept mean03_266_b4 ?_
  refine accept mean03_266_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_267_a4 : check data03 dataPacked03 267 (Count.a4 267) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_267_a3 : check data03 dataPacked03 267 (Count.a3 267) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_267_b4 : check data03 dataPacked03 267 (Count.b4 267) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_267_b3 : check data03 dataPacked03 267 (Count.b3 267) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_267 : core data03 dataPacked03 267 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_267_a4 ?_
  refine accept mean03_267_a3 ?_
  refine accept mean03_267_b4 ?_
  refine accept mean03_267_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_268_a4 : check data03 dataPacked03 268 (Count.a4 268) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_268_a3 : check data03 dataPacked03 268 (Count.a3 268) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_268_b4 : check data03 dataPacked03 268 (Count.b4 268) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_268_b3 : check data03 dataPacked03 268 (Count.b3 268) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_268 : core data03 dataPacked03 268 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_268_a4 ?_
  refine accept mean03_268_a3 ?_
  refine accept mean03_268_b4 ?_
  refine accept mean03_268_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_269_a4 : check data03 dataPacked03 269 (Count.a4 269) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_269_a3 : check data03 dataPacked03 269 (Count.a3 269) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_269_b4 : check data03 dataPacked03 269 (Count.b4 269) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_269_b3 : check data03 dataPacked03 269 (Count.b3 269) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_269 : core data03 dataPacked03 269 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_269_a4 ?_
  refine accept mean03_269_a3 ?_
  refine accept mean03_269_b4 ?_
  refine accept mean03_269_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_270_a4 : check data03 dataPacked03 270 (Count.a4 270) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_270_a3 : check data03 dataPacked03 270 (Count.a3 270) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_270_b4 : check data03 dataPacked03 270 (Count.b4 270) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_270_b3 : check data03 dataPacked03 270 (Count.b3 270) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_270 : core data03 dataPacked03 270 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_270_a4 ?_
  refine accept mean03_270_a3 ?_
  refine accept mean03_270_b4 ?_
  refine accept mean03_270_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_271_a4 : check data03 dataPacked03 271 (Count.a4 271) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_271_a3 : check data03 dataPacked03 271 (Count.a3 271) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_271_b4 : check data03 dataPacked03 271 (Count.b4 271) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_271_b3 : check data03 dataPacked03 271 (Count.b3 271) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_271 : core data03 dataPacked03 271 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_271_a4 ?_
  refine accept mean03_271_a3 ?_
  refine accept mean03_271_b4 ?_
  refine accept mean03_271_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE03V264 : Segment data03 dataPacked03 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean03_264)
  (single mean03_265))
  (join 266 1 1
  (single mean03_266)
  (single mean03_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean03_268)
  (single mean03_269))
  (join 270 1 1
  (single mean03_270)
  (single mean03_271))))

end Reservations.Exterior.CertKernel.Ultra
