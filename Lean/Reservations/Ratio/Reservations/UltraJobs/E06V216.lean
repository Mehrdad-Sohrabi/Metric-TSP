import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData06

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean06_216_a4 : check data06 dataPacked06 216 (Count.a4 216) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_216_a3 : check data06 dataPacked06 216 (Count.a3 216) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_216_b4 : check data06 dataPacked06 216 (Count.b4 216) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_216_b3 : check data06 dataPacked06 216 (Count.b3 216) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_216 : core data06 dataPacked06 216 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_216_a4 ?_
  refine accept mean06_216_a3 ?_
  refine accept mean06_216_b4 ?_
  refine accept mean06_216_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_217_a4 : check data06 dataPacked06 217 (Count.a4 217) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_217_a3 : check data06 dataPacked06 217 (Count.a3 217) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_217_b4 : check data06 dataPacked06 217 (Count.b4 217) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_217_b3 : check data06 dataPacked06 217 (Count.b3 217) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_217 : core data06 dataPacked06 217 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_217_a4 ?_
  refine accept mean06_217_a3 ?_
  refine accept mean06_217_b4 ?_
  refine accept mean06_217_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_218_a4 : check data06 dataPacked06 218 (Count.a4 218) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_218_a3 : check data06 dataPacked06 218 (Count.a3 218) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_218_b4 : check data06 dataPacked06 218 (Count.b4 218) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_218_b3 : check data06 dataPacked06 218 (Count.b3 218) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_218 : core data06 dataPacked06 218 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_218_a4 ?_
  refine accept mean06_218_a3 ?_
  refine accept mean06_218_b4 ?_
  refine accept mean06_218_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_219_a4 : check data06 dataPacked06 219 (Count.a4 219) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_219_a3 : check data06 dataPacked06 219 (Count.a3 219) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_219_b4 : check data06 dataPacked06 219 (Count.b4 219) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_219_b3 : check data06 dataPacked06 219 (Count.b3 219) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_219 : core data06 dataPacked06 219 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_219_a4 ?_
  refine accept mean06_219_a3 ?_
  refine accept mean06_219_b4 ?_
  refine accept mean06_219_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_220_a4 : check data06 dataPacked06 220 (Count.a4 220) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_220_a3 : check data06 dataPacked06 220 (Count.a3 220) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_220_b4 : check data06 dataPacked06 220 (Count.b4 220) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_220_b3 : check data06 dataPacked06 220 (Count.b3 220) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_220 : core data06 dataPacked06 220 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_220_a4 ?_
  refine accept mean06_220_a3 ?_
  refine accept mean06_220_b4 ?_
  refine accept mean06_220_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_221_a4 : check data06 dataPacked06 221 (Count.a4 221) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_221_a3 : check data06 dataPacked06 221 (Count.a3 221) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_221_b4 : check data06 dataPacked06 221 (Count.b4 221) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_221_b3 : check data06 dataPacked06 221 (Count.b3 221) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_221 : core data06 dataPacked06 221 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_221_a4 ?_
  refine accept mean06_221_a3 ?_
  refine accept mean06_221_b4 ?_
  refine accept mean06_221_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_222_a4 : check data06 dataPacked06 222 (Count.a4 222) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_222_a3 : check data06 dataPacked06 222 (Count.a3 222) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_222_b4 : check data06 dataPacked06 222 (Count.b4 222) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_222_b3 : check data06 dataPacked06 222 (Count.b3 222) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_222 : core data06 dataPacked06 222 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_222_a4 ?_
  refine accept mean06_222_a3 ?_
  refine accept mean06_222_b4 ?_
  refine accept mean06_222_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean06_223_a4 : check data06 dataPacked06 223 (Count.a4 223) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_223_a3 : check data06 dataPacked06 223 (Count.a3 223) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_223_b4 : check data06 dataPacked06 223 (Count.b4 223) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_223_b3 : check data06 dataPacked06 223 (Count.b3 223) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_223 : core data06 dataPacked06 223 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_223_a4 ?_
  refine accept mean06_223_a3 ?_
  refine accept mean06_223_b4 ?_
  refine accept mean06_223_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE06V216 : Segment data06 dataPacked06 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean06_216)
  (single mean06_217))
  (join 218 1 1
  (single mean06_218)
  (single mean06_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean06_220)
  (single mean06_221))
  (join 222 1 1
  (single mean06_222)
  (single mean06_223))))

end Reservations.Exterior.CertKernel.Ultra
