import Reservations.Numeric.E11V264
import Reservations.Numeric.E11V272
import Reservations.Numeric.E11V280
import Reservations.Numeric.E11V288
import Reservations.Numeric.E11V296
import Reservations.UltraData11
import Reservations.UltraPairing
import Reservations.UltraSegments

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean11_264_a4 : check data11 dataPacked11 264 (Count.a4 264) = true := numeric_to_check (Count.a4 264) Numeric.ok_11_264_a4 (by decide +kernel) (by rfl)
private theorem mean11_264_a3 : check data11 dataPacked11 264 (Count.a3 264) = true := numeric_to_check (Count.a3 264) Numeric.ok_11_264_a3 (by decide +kernel) (by rfl)
private theorem mean11_264_b4 : check data11 dataPacked11 264 (Count.b4 264) = true := numeric_to_check (Count.b4 264) Numeric.ok_11_264_b4 (by decide +kernel) (by rfl)
private theorem mean11_264_b3 : check data11 dataPacked11 264 (Count.b3 264) = true := numeric_to_check (Count.b3 264) Numeric.ok_11_264_b3 (by decide +kernel) (by rfl)

private theorem mean11_264 : core data11 dataPacked11 264 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_264_a4 ?_
  refine accept mean11_264_a3 ?_
  refine accept mean11_264_b4 ?_
  refine accept mean11_264_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_265_a4 : check data11 dataPacked11 265 (Count.a4 265) = true := numeric_to_check (Count.a4 265) Numeric.ok_11_265_a4 (by decide +kernel) (by rfl)
private theorem mean11_265_a3 : check data11 dataPacked11 265 (Count.a3 265) = true := numeric_to_check (Count.a3 265) Numeric.ok_11_265_a3 (by decide +kernel) (by rfl)
private theorem mean11_265_b4 : check data11 dataPacked11 265 (Count.b4 265) = true := numeric_to_check (Count.b4 265) Numeric.ok_11_265_b4 (by decide +kernel) (by rfl)
private theorem mean11_265_b3 : check data11 dataPacked11 265 (Count.b3 265) = true := numeric_to_check (Count.b3 265) Numeric.ok_11_265_b3 (by decide +kernel) (by rfl)

private theorem mean11_265 : core data11 dataPacked11 265 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_265_a4 ?_
  refine accept mean11_265_a3 ?_
  refine accept mean11_265_b4 ?_
  refine accept mean11_265_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_266_a4 : check data11 dataPacked11 266 (Count.a4 266) = true := numeric_to_check (Count.a4 266) Numeric.ok_11_266_a4 (by decide +kernel) (by rfl)
private theorem mean11_266_a3 : check data11 dataPacked11 266 (Count.a3 266) = true := numeric_to_check (Count.a3 266) Numeric.ok_11_266_a3 (by decide +kernel) (by rfl)
private theorem mean11_266_b4 : check data11 dataPacked11 266 (Count.b4 266) = true := numeric_to_check (Count.b4 266) Numeric.ok_11_266_b4 (by decide +kernel) (by rfl)
private theorem mean11_266_b3 : check data11 dataPacked11 266 (Count.b3 266) = true := numeric_to_check (Count.b3 266) Numeric.ok_11_266_b3 (by decide +kernel) (by rfl)

private theorem mean11_266 : core data11 dataPacked11 266 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_266_a4 ?_
  refine accept mean11_266_a3 ?_
  refine accept mean11_266_b4 ?_
  refine accept mean11_266_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_267_a4 : check data11 dataPacked11 267 (Count.a4 267) = true := numeric_to_check (Count.a4 267) Numeric.ok_11_267_a4 (by decide +kernel) (by rfl)
private theorem mean11_267_a3 : check data11 dataPacked11 267 (Count.a3 267) = true := numeric_to_check (Count.a3 267) Numeric.ok_11_267_a3 (by decide +kernel) (by rfl)
private theorem mean11_267_b4 : check data11 dataPacked11 267 (Count.b4 267) = true := numeric_to_check (Count.b4 267) Numeric.ok_11_267_b4 (by decide +kernel) (by rfl)
private theorem mean11_267_b3 : check data11 dataPacked11 267 (Count.b3 267) = true := numeric_to_check (Count.b3 267) Numeric.ok_11_267_b3 (by decide +kernel) (by rfl)

private theorem mean11_267 : core data11 dataPacked11 267 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_267_a4 ?_
  refine accept mean11_267_a3 ?_
  refine accept mean11_267_b4 ?_
  refine accept mean11_267_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_268_a4 : check data11 dataPacked11 268 (Count.a4 268) = true := numeric_to_check (Count.a4 268) Numeric.ok_11_268_a4 (by decide +kernel) (by rfl)
private theorem mean11_268_a3 : check data11 dataPacked11 268 (Count.a3 268) = true := numeric_to_check (Count.a3 268) Numeric.ok_11_268_a3 (by decide +kernel) (by rfl)
private theorem mean11_268_b4 : check data11 dataPacked11 268 (Count.b4 268) = true := numeric_to_check (Count.b4 268) Numeric.ok_11_268_b4 (by decide +kernel) (by rfl)
private theorem mean11_268_b3 : check data11 dataPacked11 268 (Count.b3 268) = true := numeric_to_check (Count.b3 268) Numeric.ok_11_268_b3 (by decide +kernel) (by rfl)

private theorem mean11_268 : core data11 dataPacked11 268 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_268_a4 ?_
  refine accept mean11_268_a3 ?_
  refine accept mean11_268_b4 ?_
  refine accept mean11_268_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_269_a4 : check data11 dataPacked11 269 (Count.a4 269) = true := numeric_to_check (Count.a4 269) Numeric.ok_11_269_a4 (by decide +kernel) (by rfl)
private theorem mean11_269_a3 : check data11 dataPacked11 269 (Count.a3 269) = true := numeric_to_check (Count.a3 269) Numeric.ok_11_269_a3 (by decide +kernel) (by rfl)
private theorem mean11_269_b4 : check data11 dataPacked11 269 (Count.b4 269) = true := numeric_to_check (Count.b4 269) Numeric.ok_11_269_b4 (by decide +kernel) (by rfl)
private theorem mean11_269_b3 : check data11 dataPacked11 269 (Count.b3 269) = true := numeric_to_check (Count.b3 269) Numeric.ok_11_269_b3 (by decide +kernel) (by rfl)

private theorem mean11_269 : core data11 dataPacked11 269 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_269_a4 ?_
  refine accept mean11_269_a3 ?_
  refine accept mean11_269_b4 ?_
  refine accept mean11_269_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_270_a4 : check data11 dataPacked11 270 (Count.a4 270) = true := numeric_to_check (Count.a4 270) Numeric.ok_11_270_a4 (by decide +kernel) (by rfl)
private theorem mean11_270_a3 : check data11 dataPacked11 270 (Count.a3 270) = true := numeric_to_check (Count.a3 270) Numeric.ok_11_270_a3 (by decide +kernel) (by rfl)
private theorem mean11_270_b4 : check data11 dataPacked11 270 (Count.b4 270) = true := numeric_to_check (Count.b4 270) Numeric.ok_11_270_b4 (by decide +kernel) (by rfl)
private theorem mean11_270_b3 : check data11 dataPacked11 270 (Count.b3 270) = true := numeric_to_check (Count.b3 270) Numeric.ok_11_270_b3 (by decide +kernel) (by rfl)

private theorem mean11_270 : core data11 dataPacked11 270 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_270_a4 ?_
  refine accept mean11_270_a3 ?_
  refine accept mean11_270_b4 ?_
  refine accept mean11_270_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_271_a4 : check data11 dataPacked11 271 (Count.a4 271) = true := numeric_to_check (Count.a4 271) Numeric.ok_11_271_a4 (by decide +kernel) (by rfl)
private theorem mean11_271_a3 : check data11 dataPacked11 271 (Count.a3 271) = true := numeric_to_check (Count.a3 271) Numeric.ok_11_271_a3 (by decide +kernel) (by rfl)
private theorem mean11_271_b4 : check data11 dataPacked11 271 (Count.b4 271) = true := numeric_to_check (Count.b4 271) Numeric.ok_11_271_b4 (by decide +kernel) (by rfl)
private theorem mean11_271_b3 : check data11 dataPacked11 271 (Count.b3 271) = true := numeric_to_check (Count.b3 271) Numeric.ok_11_271_b3 (by decide +kernel) (by rfl)

private theorem mean11_271 : core data11 dataPacked11 271 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_271_a4 ?_
  refine accept mean11_271_a3 ?_
  refine accept mean11_271_b4 ?_
  refine accept mean11_271_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE11V264 : Segment data11 dataPacked11 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean11_264)
  (single mean11_265))
  (join 266 1 1
  (single mean11_266)
  (single mean11_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean11_268)
  (single mean11_269))
  (join 270 1 1
  (single mean11_270)
  (single mean11_271))))


private theorem mean11_272_a4 : check data11 dataPacked11 272 (Count.a4 272) = true := numeric_to_check (Count.a4 272) Numeric.ok_11_272_a4 (by decide +kernel) (by rfl)
private theorem mean11_272_a3 : check data11 dataPacked11 272 (Count.a3 272) = true := numeric_to_check (Count.a3 272) Numeric.ok_11_272_a3 (by decide +kernel) (by rfl)
private theorem mean11_272_b4 : check data11 dataPacked11 272 (Count.b4 272) = true := numeric_to_check (Count.b4 272) Numeric.ok_11_272_b4 (by decide +kernel) (by rfl)
private theorem mean11_272_b3 : check data11 dataPacked11 272 (Count.b3 272) = true := numeric_to_check (Count.b3 272) Numeric.ok_11_272_b3 (by decide +kernel) (by rfl)

private theorem mean11_272 : core data11 dataPacked11 272 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_272_a4 ?_
  refine accept mean11_272_a3 ?_
  refine accept mean11_272_b4 ?_
  refine accept mean11_272_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_273_a4 : check data11 dataPacked11 273 (Count.a4 273) = true := numeric_to_check (Count.a4 273) Numeric.ok_11_273_a4 (by decide +kernel) (by rfl)
private theorem mean11_273_a3 : check data11 dataPacked11 273 (Count.a3 273) = true := numeric_to_check (Count.a3 273) Numeric.ok_11_273_a3 (by decide +kernel) (by rfl)
private theorem mean11_273_b4 : check data11 dataPacked11 273 (Count.b4 273) = true := numeric_to_check (Count.b4 273) Numeric.ok_11_273_b4 (by decide +kernel) (by rfl)
private theorem mean11_273_b3 : check data11 dataPacked11 273 (Count.b3 273) = true := numeric_to_check (Count.b3 273) Numeric.ok_11_273_b3 (by decide +kernel) (by rfl)

private theorem mean11_273 : core data11 dataPacked11 273 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_273_a4 ?_
  refine accept mean11_273_a3 ?_
  refine accept mean11_273_b4 ?_
  refine accept mean11_273_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_274_a4 : check data11 dataPacked11 274 (Count.a4 274) = true := numeric_to_check (Count.a4 274) Numeric.ok_11_274_a4 (by decide +kernel) (by rfl)
private theorem mean11_274_a3 : check data11 dataPacked11 274 (Count.a3 274) = true := numeric_to_check (Count.a3 274) Numeric.ok_11_274_a3 (by decide +kernel) (by rfl)
private theorem mean11_274_b4 : check data11 dataPacked11 274 (Count.b4 274) = true := numeric_to_check (Count.b4 274) Numeric.ok_11_274_b4 (by decide +kernel) (by rfl)
private theorem mean11_274_b3 : check data11 dataPacked11 274 (Count.b3 274) = true := numeric_to_check (Count.b3 274) Numeric.ok_11_274_b3 (by decide +kernel) (by rfl)

private theorem mean11_274 : core data11 dataPacked11 274 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_274_a4 ?_
  refine accept mean11_274_a3 ?_
  refine accept mean11_274_b4 ?_
  refine accept mean11_274_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_275_a4 : check data11 dataPacked11 275 (Count.a4 275) = true := numeric_to_check (Count.a4 275) Numeric.ok_11_275_a4 (by decide +kernel) (by rfl)
private theorem mean11_275_a3 : check data11 dataPacked11 275 (Count.a3 275) = true := numeric_to_check (Count.a3 275) Numeric.ok_11_275_a3 (by decide +kernel) (by rfl)
private theorem mean11_275_b4 : check data11 dataPacked11 275 (Count.b4 275) = true := numeric_to_check (Count.b4 275) Numeric.ok_11_275_b4 (by decide +kernel) (by rfl)
private theorem mean11_275_b3 : check data11 dataPacked11 275 (Count.b3 275) = true := numeric_to_check (Count.b3 275) Numeric.ok_11_275_b3 (by decide +kernel) (by rfl)

private theorem mean11_275 : core data11 dataPacked11 275 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_275_a4 ?_
  refine accept mean11_275_a3 ?_
  refine accept mean11_275_b4 ?_
  refine accept mean11_275_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_276_a4 : check data11 dataPacked11 276 (Count.a4 276) = true := numeric_to_check (Count.a4 276) Numeric.ok_11_276_a4 (by decide +kernel) (by rfl)
private theorem mean11_276_a3 : check data11 dataPacked11 276 (Count.a3 276) = true := numeric_to_check (Count.a3 276) Numeric.ok_11_276_a3 (by decide +kernel) (by rfl)
private theorem mean11_276_b4 : check data11 dataPacked11 276 (Count.b4 276) = true := numeric_to_check (Count.b4 276) Numeric.ok_11_276_b4 (by decide +kernel) (by rfl)
private theorem mean11_276_b3 : check data11 dataPacked11 276 (Count.b3 276) = true := numeric_to_check (Count.b3 276) Numeric.ok_11_276_b3 (by decide +kernel) (by rfl)

private theorem mean11_276 : core data11 dataPacked11 276 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_276_a4 ?_
  refine accept mean11_276_a3 ?_
  refine accept mean11_276_b4 ?_
  refine accept mean11_276_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_277_a4 : check data11 dataPacked11 277 (Count.a4 277) = true := numeric_to_check (Count.a4 277) Numeric.ok_11_277_a4 (by decide +kernel) (by rfl)
private theorem mean11_277_a3 : check data11 dataPacked11 277 (Count.a3 277) = true := numeric_to_check (Count.a3 277) Numeric.ok_11_277_a3 (by decide +kernel) (by rfl)
private theorem mean11_277_b4 : check data11 dataPacked11 277 (Count.b4 277) = true := numeric_to_check (Count.b4 277) Numeric.ok_11_277_b4 (by decide +kernel) (by rfl)
private theorem mean11_277_b3 : check data11 dataPacked11 277 (Count.b3 277) = true := numeric_to_check (Count.b3 277) Numeric.ok_11_277_b3 (by decide +kernel) (by rfl)

private theorem mean11_277 : core data11 dataPacked11 277 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_277_a4 ?_
  refine accept mean11_277_a3 ?_
  refine accept mean11_277_b4 ?_
  refine accept mean11_277_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_278_a4 : check data11 dataPacked11 278 (Count.a4 278) = true := numeric_to_check (Count.a4 278) Numeric.ok_11_278_a4 (by decide +kernel) (by rfl)
private theorem mean11_278_a3 : check data11 dataPacked11 278 (Count.a3 278) = true := numeric_to_check (Count.a3 278) Numeric.ok_11_278_a3 (by decide +kernel) (by rfl)
private theorem mean11_278_b4 : check data11 dataPacked11 278 (Count.b4 278) = true := numeric_to_check (Count.b4 278) Numeric.ok_11_278_b4 (by decide +kernel) (by rfl)
private theorem mean11_278_b3 : check data11 dataPacked11 278 (Count.b3 278) = true := numeric_to_check (Count.b3 278) Numeric.ok_11_278_b3 (by decide +kernel) (by rfl)

private theorem mean11_278 : core data11 dataPacked11 278 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_278_a4 ?_
  refine accept mean11_278_a3 ?_
  refine accept mean11_278_b4 ?_
  refine accept mean11_278_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_279_a4 : check data11 dataPacked11 279 (Count.a4 279) = true := numeric_to_check (Count.a4 279) Numeric.ok_11_279_a4 (by decide +kernel) (by rfl)
private theorem mean11_279_a3 : check data11 dataPacked11 279 (Count.a3 279) = true := numeric_to_check (Count.a3 279) Numeric.ok_11_279_a3 (by decide +kernel) (by rfl)
private theorem mean11_279_b4 : check data11 dataPacked11 279 (Count.b4 279) = true := numeric_to_check (Count.b4 279) Numeric.ok_11_279_b4 (by decide +kernel) (by rfl)
private theorem mean11_279_b3 : check data11 dataPacked11 279 (Count.b3 279) = true := numeric_to_check (Count.b3 279) Numeric.ok_11_279_b3 (by decide +kernel) (by rfl)

private theorem mean11_279 : core data11 dataPacked11 279 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_279_a4 ?_
  refine accept mean11_279_a3 ?_
  refine accept mean11_279_b4 ?_
  refine accept mean11_279_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE11V272 : Segment data11 dataPacked11 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean11_272)
  (single mean11_273))
  (join 274 1 1
  (single mean11_274)
  (single mean11_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean11_276)
  (single mean11_277))
  (join 278 1 1
  (single mean11_278)
  (single mean11_279))))


private theorem mean11_280_a4 : check data11 dataPacked11 280 (Count.a4 280) = true := numeric_to_check (Count.a4 280) Numeric.ok_11_280_a4 (by decide +kernel) (by rfl)
private theorem mean11_280_a3 : check data11 dataPacked11 280 (Count.a3 280) = true := numeric_to_check (Count.a3 280) Numeric.ok_11_280_a3 (by decide +kernel) (by rfl)
private theorem mean11_280_b4 : check data11 dataPacked11 280 (Count.b4 280) = true := numeric_to_check (Count.b4 280) Numeric.ok_11_280_b4 (by decide +kernel) (by rfl)
private theorem mean11_280_b3 : check data11 dataPacked11 280 (Count.b3 280) = true := numeric_to_check (Count.b3 280) Numeric.ok_11_280_b3 (by decide +kernel) (by rfl)

private theorem mean11_280 : core data11 dataPacked11 280 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_280_a4 ?_
  refine accept mean11_280_a3 ?_
  refine accept mean11_280_b4 ?_
  refine accept mean11_280_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_281_a4 : check data11 dataPacked11 281 (Count.a4 281) = true := numeric_to_check (Count.a4 281) Numeric.ok_11_281_a4 (by decide +kernel) (by rfl)
private theorem mean11_281_a3 : check data11 dataPacked11 281 (Count.a3 281) = true := numeric_to_check (Count.a3 281) Numeric.ok_11_281_a3 (by decide +kernel) (by rfl)
private theorem mean11_281_b4 : check data11 dataPacked11 281 (Count.b4 281) = true := numeric_to_check (Count.b4 281) Numeric.ok_11_281_b4 (by decide +kernel) (by rfl)
private theorem mean11_281_b3 : check data11 dataPacked11 281 (Count.b3 281) = true := numeric_to_check (Count.b3 281) Numeric.ok_11_281_b3 (by decide +kernel) (by rfl)

private theorem mean11_281 : core data11 dataPacked11 281 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_281_a4 ?_
  refine accept mean11_281_a3 ?_
  refine accept mean11_281_b4 ?_
  refine accept mean11_281_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_282_a4 : check data11 dataPacked11 282 (Count.a4 282) = true := numeric_to_check (Count.a4 282) Numeric.ok_11_282_a4 (by decide +kernel) (by rfl)
private theorem mean11_282_a3 : check data11 dataPacked11 282 (Count.a3 282) = true := numeric_to_check (Count.a3 282) Numeric.ok_11_282_a3 (by decide +kernel) (by rfl)
private theorem mean11_282_b4 : check data11 dataPacked11 282 (Count.b4 282) = true := numeric_to_check (Count.b4 282) Numeric.ok_11_282_b4 (by decide +kernel) (by rfl)
private theorem mean11_282_b3 : check data11 dataPacked11 282 (Count.b3 282) = true := numeric_to_check (Count.b3 282) Numeric.ok_11_282_b3 (by decide +kernel) (by rfl)

private theorem mean11_282 : core data11 dataPacked11 282 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_282_a4 ?_
  refine accept mean11_282_a3 ?_
  refine accept mean11_282_b4 ?_
  refine accept mean11_282_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_283_a4 : check data11 dataPacked11 283 (Count.a4 283) = true := numeric_to_check (Count.a4 283) Numeric.ok_11_283_a4 (by decide +kernel) (by rfl)
private theorem mean11_283_a3 : check data11 dataPacked11 283 (Count.a3 283) = true := numeric_to_check (Count.a3 283) Numeric.ok_11_283_a3 (by decide +kernel) (by rfl)
private theorem mean11_283_b4 : check data11 dataPacked11 283 (Count.b4 283) = true := numeric_to_check (Count.b4 283) Numeric.ok_11_283_b4 (by decide +kernel) (by rfl)
private theorem mean11_283_b3 : check data11 dataPacked11 283 (Count.b3 283) = true := numeric_to_check (Count.b3 283) Numeric.ok_11_283_b3 (by decide +kernel) (by rfl)

private theorem mean11_283 : core data11 dataPacked11 283 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_283_a4 ?_
  refine accept mean11_283_a3 ?_
  refine accept mean11_283_b4 ?_
  refine accept mean11_283_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_284_a4 : check data11 dataPacked11 284 (Count.a4 284) = true := numeric_to_check (Count.a4 284) Numeric.ok_11_284_a4 (by decide +kernel) (by rfl)
private theorem mean11_284_a3 : check data11 dataPacked11 284 (Count.a3 284) = true := numeric_to_check (Count.a3 284) Numeric.ok_11_284_a3 (by decide +kernel) (by rfl)
private theorem mean11_284_b4 : check data11 dataPacked11 284 (Count.b4 284) = true := numeric_to_check (Count.b4 284) Numeric.ok_11_284_b4 (by decide +kernel) (by rfl)
private theorem mean11_284_b3 : check data11 dataPacked11 284 (Count.b3 284) = true := numeric_to_check (Count.b3 284) Numeric.ok_11_284_b3 (by decide +kernel) (by rfl)

private theorem mean11_284 : core data11 dataPacked11 284 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_284_a4 ?_
  refine accept mean11_284_a3 ?_
  refine accept mean11_284_b4 ?_
  refine accept mean11_284_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_285_a4 : check data11 dataPacked11 285 (Count.a4 285) = true := numeric_to_check (Count.a4 285) Numeric.ok_11_285_a4 (by decide +kernel) (by rfl)
private theorem mean11_285_a3 : check data11 dataPacked11 285 (Count.a3 285) = true := numeric_to_check (Count.a3 285) Numeric.ok_11_285_a3 (by decide +kernel) (by rfl)
private theorem mean11_285_b4 : check data11 dataPacked11 285 (Count.b4 285) = true := numeric_to_check (Count.b4 285) Numeric.ok_11_285_b4 (by decide +kernel) (by rfl)
private theorem mean11_285_b3 : check data11 dataPacked11 285 (Count.b3 285) = true := numeric_to_check (Count.b3 285) Numeric.ok_11_285_b3 (by decide +kernel) (by rfl)

private theorem mean11_285 : core data11 dataPacked11 285 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_285_a4 ?_
  refine accept mean11_285_a3 ?_
  refine accept mean11_285_b4 ?_
  refine accept mean11_285_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_286_a4 : check data11 dataPacked11 286 (Count.a4 286) = true := numeric_to_check (Count.a4 286) Numeric.ok_11_286_a4 (by decide +kernel) (by rfl)
private theorem mean11_286_a3 : check data11 dataPacked11 286 (Count.a3 286) = true := numeric_to_check (Count.a3 286) Numeric.ok_11_286_a3 (by decide +kernel) (by rfl)
private theorem mean11_286_b4 : check data11 dataPacked11 286 (Count.b4 286) = true := numeric_to_check (Count.b4 286) Numeric.ok_11_286_b4 (by decide +kernel) (by rfl)
private theorem mean11_286_b3 : check data11 dataPacked11 286 (Count.b3 286) = true := numeric_to_check (Count.b3 286) Numeric.ok_11_286_b3 (by decide +kernel) (by rfl)

private theorem mean11_286 : core data11 dataPacked11 286 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_286_a4 ?_
  refine accept mean11_286_a3 ?_
  refine accept mean11_286_b4 ?_
  refine accept mean11_286_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_287_a4 : check data11 dataPacked11 287 (Count.a4 287) = true := numeric_to_check (Count.a4 287) Numeric.ok_11_287_a4 (by decide +kernel) (by rfl)
private theorem mean11_287_a3 : check data11 dataPacked11 287 (Count.a3 287) = true := numeric_to_check (Count.a3 287) Numeric.ok_11_287_a3 (by decide +kernel) (by rfl)
private theorem mean11_287_b4 : check data11 dataPacked11 287 (Count.b4 287) = true := numeric_to_check (Count.b4 287) Numeric.ok_11_287_b4 (by decide +kernel) (by rfl)
private theorem mean11_287_b3 : check data11 dataPacked11 287 (Count.b3 287) = true := numeric_to_check (Count.b3 287) Numeric.ok_11_287_b3 (by decide +kernel) (by rfl)

private theorem mean11_287 : core data11 dataPacked11 287 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_287_a4 ?_
  refine accept mean11_287_a3 ?_
  refine accept mean11_287_b4 ?_
  refine accept mean11_287_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE11V280 : Segment data11 dataPacked11 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean11_280)
  (single mean11_281))
  (join 282 1 1
  (single mean11_282)
  (single mean11_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean11_284)
  (single mean11_285))
  (join 286 1 1
  (single mean11_286)
  (single mean11_287))))


private theorem mean11_288_a4 : check data11 dataPacked11 288 (Count.a4 288) = true := numeric_to_check (Count.a4 288) Numeric.ok_11_288_a4 (by decide +kernel) (by rfl)
private theorem mean11_288_a3 : check data11 dataPacked11 288 (Count.a3 288) = true := numeric_to_check (Count.a3 288) Numeric.ok_11_288_a3 (by decide +kernel) (by rfl)
private theorem mean11_288_b4 : check data11 dataPacked11 288 (Count.b4 288) = true := numeric_to_check (Count.b4 288) Numeric.ok_11_288_b4 (by decide +kernel) (by rfl)
private theorem mean11_288_b3 : check data11 dataPacked11 288 (Count.b3 288) = true := numeric_to_check (Count.b3 288) Numeric.ok_11_288_b3 (by decide +kernel) (by rfl)

private theorem mean11_288 : core data11 dataPacked11 288 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_288_a4 ?_
  refine accept mean11_288_a3 ?_
  refine accept mean11_288_b4 ?_
  refine accept mean11_288_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_289_a4 : check data11 dataPacked11 289 (Count.a4 289) = true := numeric_to_check (Count.a4 289) Numeric.ok_11_289_a4 (by decide +kernel) (by rfl)
private theorem mean11_289_a3 : check data11 dataPacked11 289 (Count.a3 289) = true := numeric_to_check (Count.a3 289) Numeric.ok_11_289_a3 (by decide +kernel) (by rfl)
private theorem mean11_289_b4 : check data11 dataPacked11 289 (Count.b4 289) = true := numeric_to_check (Count.b4 289) Numeric.ok_11_289_b4 (by decide +kernel) (by rfl)
private theorem mean11_289_b3 : check data11 dataPacked11 289 (Count.b3 289) = true := numeric_to_check (Count.b3 289) Numeric.ok_11_289_b3 (by decide +kernel) (by rfl)

private theorem mean11_289 : core data11 dataPacked11 289 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_289_a4 ?_
  refine accept mean11_289_a3 ?_
  refine accept mean11_289_b4 ?_
  refine accept mean11_289_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_290_a4 : check data11 dataPacked11 290 (Count.a4 290) = true := numeric_to_check (Count.a4 290) Numeric.ok_11_290_a4 (by decide +kernel) (by rfl)
private theorem mean11_290_a3 : check data11 dataPacked11 290 (Count.a3 290) = true := numeric_to_check (Count.a3 290) Numeric.ok_11_290_a3 (by decide +kernel) (by rfl)
private theorem mean11_290_b4 : check data11 dataPacked11 290 (Count.b4 290) = true := numeric_to_check (Count.b4 290) Numeric.ok_11_290_b4 (by decide +kernel) (by rfl)
private theorem mean11_290_b3 : check data11 dataPacked11 290 (Count.b3 290) = true := numeric_to_check (Count.b3 290) Numeric.ok_11_290_b3 (by decide +kernel) (by rfl)

private theorem mean11_290 : core data11 dataPacked11 290 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_290_a4 ?_
  refine accept mean11_290_a3 ?_
  refine accept mean11_290_b4 ?_
  refine accept mean11_290_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_291_a4 : check data11 dataPacked11 291 (Count.a4 291) = true := numeric_to_check (Count.a4 291) Numeric.ok_11_291_a4 (by decide +kernel) (by rfl)
private theorem mean11_291_a3 : check data11 dataPacked11 291 (Count.a3 291) = true := numeric_to_check (Count.a3 291) Numeric.ok_11_291_a3 (by decide +kernel) (by rfl)
private theorem mean11_291_b4 : check data11 dataPacked11 291 (Count.b4 291) = true := numeric_to_check (Count.b4 291) Numeric.ok_11_291_b4 (by decide +kernel) (by rfl)
private theorem mean11_291_b3 : check data11 dataPacked11 291 (Count.b3 291) = true := numeric_to_check (Count.b3 291) Numeric.ok_11_291_b3 (by decide +kernel) (by rfl)

private theorem mean11_291 : core data11 dataPacked11 291 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_291_a4 ?_
  refine accept mean11_291_a3 ?_
  refine accept mean11_291_b4 ?_
  refine accept mean11_291_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_292_a4 : check data11 dataPacked11 292 (Count.a4 292) = true := numeric_to_check (Count.a4 292) Numeric.ok_11_292_a4 (by decide +kernel) (by rfl)
private theorem mean11_292_a3 : check data11 dataPacked11 292 (Count.a3 292) = true := numeric_to_check (Count.a3 292) Numeric.ok_11_292_a3 (by decide +kernel) (by rfl)
private theorem mean11_292_b4 : check data11 dataPacked11 292 (Count.b4 292) = true := numeric_to_check (Count.b4 292) Numeric.ok_11_292_b4 (by decide +kernel) (by rfl)
private theorem mean11_292_b3 : check data11 dataPacked11 292 (Count.b3 292) = true := numeric_to_check (Count.b3 292) Numeric.ok_11_292_b3 (by decide +kernel) (by rfl)

private theorem mean11_292 : core data11 dataPacked11 292 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_292_a4 ?_
  refine accept mean11_292_a3 ?_
  refine accept mean11_292_b4 ?_
  refine accept mean11_292_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_293_a4 : check data11 dataPacked11 293 (Count.a4 293) = true := numeric_to_check (Count.a4 293) Numeric.ok_11_293_a4 (by decide +kernel) (by rfl)
private theorem mean11_293_a3 : check data11 dataPacked11 293 (Count.a3 293) = true := numeric_to_check (Count.a3 293) Numeric.ok_11_293_a3 (by decide +kernel) (by rfl)
private theorem mean11_293_b4 : check data11 dataPacked11 293 (Count.b4 293) = true := numeric_to_check (Count.b4 293) Numeric.ok_11_293_b4 (by decide +kernel) (by rfl)
private theorem mean11_293_b3 : check data11 dataPacked11 293 (Count.b3 293) = true := numeric_to_check (Count.b3 293) Numeric.ok_11_293_b3 (by decide +kernel) (by rfl)

private theorem mean11_293 : core data11 dataPacked11 293 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_293_a4 ?_
  refine accept mean11_293_a3 ?_
  refine accept mean11_293_b4 ?_
  refine accept mean11_293_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_294_a4 : check data11 dataPacked11 294 (Count.a4 294) = true := numeric_to_check (Count.a4 294) Numeric.ok_11_294_a4 (by decide +kernel) (by rfl)
private theorem mean11_294_a3 : check data11 dataPacked11 294 (Count.a3 294) = true := numeric_to_check (Count.a3 294) Numeric.ok_11_294_a3 (by decide +kernel) (by rfl)
private theorem mean11_294_b4 : check data11 dataPacked11 294 (Count.b4 294) = true := numeric_to_check (Count.b4 294) Numeric.ok_11_294_b4 (by decide +kernel) (by rfl)
private theorem mean11_294_b3 : check data11 dataPacked11 294 (Count.b3 294) = true := numeric_to_check (Count.b3 294) Numeric.ok_11_294_b3 (by decide +kernel) (by rfl)

private theorem mean11_294 : core data11 dataPacked11 294 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_294_a4 ?_
  refine accept mean11_294_a3 ?_
  refine accept mean11_294_b4 ?_
  refine accept mean11_294_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_295_a4 : check data11 dataPacked11 295 (Count.a4 295) = true := numeric_to_check (Count.a4 295) Numeric.ok_11_295_a4 (by decide +kernel) (by rfl)
private theorem mean11_295_a3 : check data11 dataPacked11 295 (Count.a3 295) = true := numeric_to_check (Count.a3 295) Numeric.ok_11_295_a3 (by decide +kernel) (by rfl)
private theorem mean11_295_b4 : check data11 dataPacked11 295 (Count.b4 295) = true := numeric_to_check (Count.b4 295) Numeric.ok_11_295_b4 (by decide +kernel) (by rfl)
private theorem mean11_295_b3 : check data11 dataPacked11 295 (Count.b3 295) = true := numeric_to_check (Count.b3 295) Numeric.ok_11_295_b3 (by decide +kernel) (by rfl)

private theorem mean11_295 : core data11 dataPacked11 295 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_295_a4 ?_
  refine accept mean11_295_a3 ?_
  refine accept mean11_295_b4 ?_
  refine accept mean11_295_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE11V288 : Segment data11 dataPacked11 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean11_288)
  (single mean11_289))
  (join 290 1 1
  (single mean11_290)
  (single mean11_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean11_292)
  (single mean11_293))
  (join 294 1 1
  (single mean11_294)
  (single mean11_295))))


private theorem mean11_296_a4 : check data11 dataPacked11 296 (Count.a4 296) = true := numeric_to_check (Count.a4 296) Numeric.ok_11_296_a4 (by decide +kernel) (by rfl)
private theorem mean11_296_a3 : check data11 dataPacked11 296 (Count.a3 296) = true := numeric_to_check (Count.a3 296) Numeric.ok_11_296_a3 (by decide +kernel) (by rfl)
private theorem mean11_296_b4 : check data11 dataPacked11 296 (Count.b4 296) = true := numeric_to_check (Count.b4 296) Numeric.ok_11_296_b4 (by decide +kernel) (by rfl)
private theorem mean11_296_b3 : check data11 dataPacked11 296 (Count.b3 296) = true := numeric_to_check (Count.b3 296) Numeric.ok_11_296_b3 (by decide +kernel) (by rfl)

private theorem mean11_296 : core data11 dataPacked11 296 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_296_a4 ?_
  refine accept mean11_296_a3 ?_
  refine accept mean11_296_b4 ?_
  refine accept mean11_296_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_297_a4 : check data11 dataPacked11 297 (Count.a4 297) = true := numeric_to_check (Count.a4 297) Numeric.ok_11_297_a4 (by decide +kernel) (by rfl)
private theorem mean11_297_a3 : check data11 dataPacked11 297 (Count.a3 297) = true := numeric_to_check (Count.a3 297) Numeric.ok_11_297_a3 (by decide +kernel) (by rfl)
private theorem mean11_297_b4 : check data11 dataPacked11 297 (Count.b4 297) = true := numeric_to_check (Count.b4 297) Numeric.ok_11_297_b4 (by decide +kernel) (by rfl)
private theorem mean11_297_b3 : check data11 dataPacked11 297 (Count.b3 297) = true := numeric_to_check (Count.b3 297) Numeric.ok_11_297_b3 (by decide +kernel) (by rfl)

private theorem mean11_297 : core data11 dataPacked11 297 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_297_a4 ?_
  refine accept mean11_297_a3 ?_
  refine accept mean11_297_b4 ?_
  refine accept mean11_297_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_298_a4 : check data11 dataPacked11 298 (Count.a4 298) = true := numeric_to_check (Count.a4 298) Numeric.ok_11_298_a4 (by decide +kernel) (by rfl)
private theorem mean11_298_a3 : check data11 dataPacked11 298 (Count.a3 298) = true := numeric_to_check (Count.a3 298) Numeric.ok_11_298_a3 (by decide +kernel) (by rfl)
private theorem mean11_298_b4 : check data11 dataPacked11 298 (Count.b4 298) = true := numeric_to_check (Count.b4 298) Numeric.ok_11_298_b4 (by decide +kernel) (by rfl)
private theorem mean11_298_b3 : check data11 dataPacked11 298 (Count.b3 298) = true := numeric_to_check (Count.b3 298) Numeric.ok_11_298_b3 (by decide +kernel) (by rfl)

private theorem mean11_298 : core data11 dataPacked11 298 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_298_a4 ?_
  refine accept mean11_298_a3 ?_
  refine accept mean11_298_b4 ?_
  refine accept mean11_298_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_299_a4 : check data11 dataPacked11 299 (Count.a4 299) = true := numeric_to_check (Count.a4 299) Numeric.ok_11_299_a4 (by decide +kernel) (by rfl)
private theorem mean11_299_a3 : check data11 dataPacked11 299 (Count.a3 299) = true := numeric_to_check (Count.a3 299) Numeric.ok_11_299_a3 (by decide +kernel) (by rfl)
private theorem mean11_299_b4 : check data11 dataPacked11 299 (Count.b4 299) = true := numeric_to_check (Count.b4 299) Numeric.ok_11_299_b4 (by decide +kernel) (by rfl)
private theorem mean11_299_b3 : check data11 dataPacked11 299 (Count.b3 299) = true := numeric_to_check (Count.b3 299) Numeric.ok_11_299_b3 (by decide +kernel) (by rfl)

private theorem mean11_299 : core data11 dataPacked11 299 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_299_a4 ?_
  refine accept mean11_299_a3 ?_
  refine accept mean11_299_b4 ?_
  refine accept mean11_299_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_300_a4 : check data11 dataPacked11 300 (Count.a4 300) = true := numeric_to_check (Count.a4 300) Numeric.ok_11_300_a4 (by decide +kernel) (by rfl)
private theorem mean11_300_b4 : check data11 dataPacked11 300 (Count.b4 300) = true := numeric_to_check (Count.b4 300) Numeric.ok_11_300_b4 (by decide +kernel) (by rfl)

private theorem mean11_300 : core data11 dataPacked11 300 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_300_a4 ?_
  refine accept mean11_300_b4 ?_
  simp [Count.active, Count.c4, Nat.blt]

theorem spanE11V296 : Segment data11 dataPacked11 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean11_296)
  (single mean11_297))
  (join 298 1 2
  (single mean11_298)
  (join 299 1 1
  (single mean11_299)
  (single mean11_300))))

end Reservations.Exterior.CertKernel.Ultra
