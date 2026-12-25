import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData06

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean06_288_a4 : check data06 dataPacked06 288 (Count.a4 288) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_288_a3 : check data06 dataPacked06 288 (Count.a3 288) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_288_b4 : check data06 dataPacked06 288 (Count.b4 288) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_288_b3 : check data06 dataPacked06 288 (Count.b3 288) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_288 : core data06 dataPacked06 288 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_288_a4 ?_
  refine accept mean06_288_a3 ?_
  refine accept mean06_288_b4 ?_
  refine accept mean06_288_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_289_a4 : check data06 dataPacked06 289 (Count.a4 289) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_289_a3 : check data06 dataPacked06 289 (Count.a3 289) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_289_b4 : check data06 dataPacked06 289 (Count.b4 289) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_289_b3 : check data06 dataPacked06 289 (Count.b3 289) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_289 : core data06 dataPacked06 289 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_289_a4 ?_
  refine accept mean06_289_a3 ?_
  refine accept mean06_289_b4 ?_
  refine accept mean06_289_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_290_a4 : check data06 dataPacked06 290 (Count.a4 290) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_290_a3 : check data06 dataPacked06 290 (Count.a3 290) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_290_b4 : check data06 dataPacked06 290 (Count.b4 290) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_290_b3 : check data06 dataPacked06 290 (Count.b3 290) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_290 : core data06 dataPacked06 290 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_290_a4 ?_
  refine accept mean06_290_a3 ?_
  refine accept mean06_290_b4 ?_
  refine accept mean06_290_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_291_a4 : check data06 dataPacked06 291 (Count.a4 291) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_291_a3 : check data06 dataPacked06 291 (Count.a3 291) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_291_b4 : check data06 dataPacked06 291 (Count.b4 291) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_291_b3 : check data06 dataPacked06 291 (Count.b3 291) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_291 : core data06 dataPacked06 291 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_291_a4 ?_
  refine accept mean06_291_a3 ?_
  refine accept mean06_291_b4 ?_
  refine accept mean06_291_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_292_a4 : check data06 dataPacked06 292 (Count.a4 292) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_292_a3 : check data06 dataPacked06 292 (Count.a3 292) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_292_b4 : check data06 dataPacked06 292 (Count.b4 292) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_292_b3 : check data06 dataPacked06 292 (Count.b3 292) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_292 : core data06 dataPacked06 292 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_292_a4 ?_
  refine accept mean06_292_a3 ?_
  refine accept mean06_292_b4 ?_
  refine accept mean06_292_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_293_a4 : check data06 dataPacked06 293 (Count.a4 293) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_293_a3 : check data06 dataPacked06 293 (Count.a3 293) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_293_b4 : check data06 dataPacked06 293 (Count.b4 293) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_293_b3 : check data06 dataPacked06 293 (Count.b3 293) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_293 : core data06 dataPacked06 293 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_293_a4 ?_
  refine accept mean06_293_a3 ?_
  refine accept mean06_293_b4 ?_
  refine accept mean06_293_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_294_a4 : check data06 dataPacked06 294 (Count.a4 294) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_294_a3 : check data06 dataPacked06 294 (Count.a3 294) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_294_b4 : check data06 dataPacked06 294 (Count.b4 294) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_294_b3 : check data06 dataPacked06 294 (Count.b3 294) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_294 : core data06 dataPacked06 294 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_294_a4 ?_
  refine accept mean06_294_a3 ?_
  refine accept mean06_294_b4 ?_
  refine accept mean06_294_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_295_a4 : check data06 dataPacked06 295 (Count.a4 295) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_295_a3 : check data06 dataPacked06 295 (Count.a3 295) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_295_b4 : check data06 dataPacked06 295 (Count.b4 295) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_295_b3 : check data06 dataPacked06 295 (Count.b3 295) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_295 : core data06 dataPacked06 295 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_295_a4 ?_
  refine accept mean06_295_a3 ?_
  refine accept mean06_295_b4 ?_
  refine accept mean06_295_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE06V288 : Segment data06 dataPacked06 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean06_288)
  (single mean06_289))
  (join 290 1 1
  (single mean06_290)
  (single mean06_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean06_292)
  (single mean06_293))
  (join 294 1 1
  (single mean06_294)
  (single mean06_295))))

end Reservations.Exterior.CertKernel.Ultra
