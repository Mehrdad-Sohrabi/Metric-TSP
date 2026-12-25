import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData03

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean03_216_a4 : check data03 dataPacked03 216 (Count.a4 216) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_216_a3 : check data03 dataPacked03 216 (Count.a3 216) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_216_b4 : check data03 dataPacked03 216 (Count.b4 216) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_216_b3 : check data03 dataPacked03 216 (Count.b3 216) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_216 : core data03 dataPacked03 216 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_216_a4 ?_
  refine accept mean03_216_a3 ?_
  refine accept mean03_216_b4 ?_
  refine accept mean03_216_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_217_a4 : check data03 dataPacked03 217 (Count.a4 217) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_217_a3 : check data03 dataPacked03 217 (Count.a3 217) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_217_b4 : check data03 dataPacked03 217 (Count.b4 217) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_217_b3 : check data03 dataPacked03 217 (Count.b3 217) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_217 : core data03 dataPacked03 217 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_217_a4 ?_
  refine accept mean03_217_a3 ?_
  refine accept mean03_217_b4 ?_
  refine accept mean03_217_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_218_a4 : check data03 dataPacked03 218 (Count.a4 218) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_218_a3 : check data03 dataPacked03 218 (Count.a3 218) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_218_b4 : check data03 dataPacked03 218 (Count.b4 218) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_218_b3 : check data03 dataPacked03 218 (Count.b3 218) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_218 : core data03 dataPacked03 218 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_218_a4 ?_
  refine accept mean03_218_a3 ?_
  refine accept mean03_218_b4 ?_
  refine accept mean03_218_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_219_a4 : check data03 dataPacked03 219 (Count.a4 219) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_219_a3 : check data03 dataPacked03 219 (Count.a3 219) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_219_b4 : check data03 dataPacked03 219 (Count.b4 219) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_219_b3 : check data03 dataPacked03 219 (Count.b3 219) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_219 : core data03 dataPacked03 219 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_219_a4 ?_
  refine accept mean03_219_a3 ?_
  refine accept mean03_219_b4 ?_
  refine accept mean03_219_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_220_a4 : check data03 dataPacked03 220 (Count.a4 220) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_220_a3 : check data03 dataPacked03 220 (Count.a3 220) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_220_b4 : check data03 dataPacked03 220 (Count.b4 220) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_220_b3 : check data03 dataPacked03 220 (Count.b3 220) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_220 : core data03 dataPacked03 220 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_220_a4 ?_
  refine accept mean03_220_a3 ?_
  refine accept mean03_220_b4 ?_
  refine accept mean03_220_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_221_a4 : check data03 dataPacked03 221 (Count.a4 221) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_221_a3 : check data03 dataPacked03 221 (Count.a3 221) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_221_b4 : check data03 dataPacked03 221 (Count.b4 221) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_221_b3 : check data03 dataPacked03 221 (Count.b3 221) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_221 : core data03 dataPacked03 221 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_221_a4 ?_
  refine accept mean03_221_a3 ?_
  refine accept mean03_221_b4 ?_
  refine accept mean03_221_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_222_a4 : check data03 dataPacked03 222 (Count.a4 222) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_222_a3 : check data03 dataPacked03 222 (Count.a3 222) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_222_b4 : check data03 dataPacked03 222 (Count.b4 222) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_222_b3 : check data03 dataPacked03 222 (Count.b3 222) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_222 : core data03 dataPacked03 222 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_222_a4 ?_
  refine accept mean03_222_a3 ?_
  refine accept mean03_222_b4 ?_
  refine accept mean03_222_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean03_223_a4 : check data03 dataPacked03 223 (Count.a4 223) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_223_a3 : check data03 dataPacked03 223 (Count.a3 223) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_223_b4 : check data03 dataPacked03 223 (Count.b4 223) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_223_b3 : check data03 dataPacked03 223 (Count.b3 223) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_223 : core data03 dataPacked03 223 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_223_a4 ?_
  refine accept mean03_223_a3 ?_
  refine accept mean03_223_b4 ?_
  refine accept mean03_223_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE03V216 : Segment data03 dataPacked03 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean03_216)
  (single mean03_217))
  (join 218 1 1
  (single mean03_218)
  (single mean03_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean03_220)
  (single mean03_221))
  (join 222 1 1
  (single mean03_222)
  (single mean03_223))))

end Reservations.Exterior.CertKernel.Ultra
