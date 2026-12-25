import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData03

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean03_288_a4 : check data03 dataPacked03 288 (Count.a4 288) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_288_a3 : check data03 dataPacked03 288 (Count.a3 288) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_288_b4 : check data03 dataPacked03 288 (Count.b4 288) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_288_b3 : check data03 dataPacked03 288 (Count.b3 288) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_288 : core data03 dataPacked03 288 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_288_a4 ?_
  refine accept mean03_288_a3 ?_
  refine accept mean03_288_b4 ?_
  refine accept mean03_288_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_289_a4 : check data03 dataPacked03 289 (Count.a4 289) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_289_a3 : check data03 dataPacked03 289 (Count.a3 289) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_289_b4 : check data03 dataPacked03 289 (Count.b4 289) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_289_b3 : check data03 dataPacked03 289 (Count.b3 289) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_289 : core data03 dataPacked03 289 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_289_a4 ?_
  refine accept mean03_289_a3 ?_
  refine accept mean03_289_b4 ?_
  refine accept mean03_289_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_290_a4 : check data03 dataPacked03 290 (Count.a4 290) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_290_a3 : check data03 dataPacked03 290 (Count.a3 290) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_290_b4 : check data03 dataPacked03 290 (Count.b4 290) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_290_b3 : check data03 dataPacked03 290 (Count.b3 290) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_290 : core data03 dataPacked03 290 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_290_a4 ?_
  refine accept mean03_290_a3 ?_
  refine accept mean03_290_b4 ?_
  refine accept mean03_290_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_291_a4 : check data03 dataPacked03 291 (Count.a4 291) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_291_a3 : check data03 dataPacked03 291 (Count.a3 291) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_291_b4 : check data03 dataPacked03 291 (Count.b4 291) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_291_b3 : check data03 dataPacked03 291 (Count.b3 291) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_291 : core data03 dataPacked03 291 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_291_a4 ?_
  refine accept mean03_291_a3 ?_
  refine accept mean03_291_b4 ?_
  refine accept mean03_291_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_292_a4 : check data03 dataPacked03 292 (Count.a4 292) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_292_a3 : check data03 dataPacked03 292 (Count.a3 292) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_292_b4 : check data03 dataPacked03 292 (Count.b4 292) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_292_b3 : check data03 dataPacked03 292 (Count.b3 292) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_292 : core data03 dataPacked03 292 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_292_a4 ?_
  refine accept mean03_292_a3 ?_
  refine accept mean03_292_b4 ?_
  refine accept mean03_292_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_293_a4 : check data03 dataPacked03 293 (Count.a4 293) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_293_a3 : check data03 dataPacked03 293 (Count.a3 293) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_293_b4 : check data03 dataPacked03 293 (Count.b4 293) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_293_b3 : check data03 dataPacked03 293 (Count.b3 293) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_293 : core data03 dataPacked03 293 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_293_a4 ?_
  refine accept mean03_293_a3 ?_
  refine accept mean03_293_b4 ?_
  refine accept mean03_293_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_294_a4 : check data03 dataPacked03 294 (Count.a4 294) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_294_a3 : check data03 dataPacked03 294 (Count.a3 294) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_294_b4 : check data03 dataPacked03 294 (Count.b4 294) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_294_b3 : check data03 dataPacked03 294 (Count.b3 294) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_294 : core data03 dataPacked03 294 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_294_a4 ?_
  refine accept mean03_294_a3 ?_
  refine accept mean03_294_b4 ?_
  refine accept mean03_294_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_295_a4 : check data03 dataPacked03 295 (Count.a4 295) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_295_a3 : check data03 dataPacked03 295 (Count.a3 295) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_295_b4 : check data03 dataPacked03 295 (Count.b4 295) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_295_b3 : check data03 dataPacked03 295 (Count.b3 295) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_295 : core data03 dataPacked03 295 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_295_a4 ?_
  refine accept mean03_295_a3 ?_
  refine accept mean03_295_b4 ?_
  refine accept mean03_295_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE03V288 : Segment data03 dataPacked03 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean03_288)
  (single mean03_289))
  (join 290 1 1
  (single mean03_290)
  (single mean03_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean03_292)
  (single mean03_293))
  (join 294 1 1
  (single mean03_294)
  (single mean03_295))))

end Reservations.Exterior.CertKernel.Ultra
