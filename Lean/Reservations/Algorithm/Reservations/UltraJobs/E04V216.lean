import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData04

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean04_216_a4 : check data04 dataPacked04 216 (Count.a4 216) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_216_a3 : check data04 dataPacked04 216 (Count.a3 216) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_216_b4 : check data04 dataPacked04 216 (Count.b4 216) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_216_b3 : check data04 dataPacked04 216 (Count.b3 216) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_216 : core data04 dataPacked04 216 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_216_a4 ?_
  refine accept mean04_216_a3 ?_
  refine accept mean04_216_b4 ?_
  refine accept mean04_216_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_217_a4 : check data04 dataPacked04 217 (Count.a4 217) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_217_a3 : check data04 dataPacked04 217 (Count.a3 217) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_217_b4 : check data04 dataPacked04 217 (Count.b4 217) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_217_b3 : check data04 dataPacked04 217 (Count.b3 217) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_217 : core data04 dataPacked04 217 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_217_a4 ?_
  refine accept mean04_217_a3 ?_
  refine accept mean04_217_b4 ?_
  refine accept mean04_217_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_218_a4 : check data04 dataPacked04 218 (Count.a4 218) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_218_a3 : check data04 dataPacked04 218 (Count.a3 218) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_218_b4 : check data04 dataPacked04 218 (Count.b4 218) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_218_b3 : check data04 dataPacked04 218 (Count.b3 218) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_218 : core data04 dataPacked04 218 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_218_a4 ?_
  refine accept mean04_218_a3 ?_
  refine accept mean04_218_b4 ?_
  refine accept mean04_218_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_219_a4 : check data04 dataPacked04 219 (Count.a4 219) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_219_a3 : check data04 dataPacked04 219 (Count.a3 219) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_219_b4 : check data04 dataPacked04 219 (Count.b4 219) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_219_b3 : check data04 dataPacked04 219 (Count.b3 219) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_219 : core data04 dataPacked04 219 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_219_a4 ?_
  refine accept mean04_219_a3 ?_
  refine accept mean04_219_b4 ?_
  refine accept mean04_219_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_220_a4 : check data04 dataPacked04 220 (Count.a4 220) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_220_a3 : check data04 dataPacked04 220 (Count.a3 220) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_220_b4 : check data04 dataPacked04 220 (Count.b4 220) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_220_b3 : check data04 dataPacked04 220 (Count.b3 220) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_220 : core data04 dataPacked04 220 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_220_a4 ?_
  refine accept mean04_220_a3 ?_
  refine accept mean04_220_b4 ?_
  refine accept mean04_220_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_221_a4 : check data04 dataPacked04 221 (Count.a4 221) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_221_a3 : check data04 dataPacked04 221 (Count.a3 221) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_221_b4 : check data04 dataPacked04 221 (Count.b4 221) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_221_b3 : check data04 dataPacked04 221 (Count.b3 221) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_221 : core data04 dataPacked04 221 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_221_a4 ?_
  refine accept mean04_221_a3 ?_
  refine accept mean04_221_b4 ?_
  refine accept mean04_221_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_222_a4 : check data04 dataPacked04 222 (Count.a4 222) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_222_a3 : check data04 dataPacked04 222 (Count.a3 222) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_222_b4 : check data04 dataPacked04 222 (Count.b4 222) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_222_b3 : check data04 dataPacked04 222 (Count.b3 222) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_222 : core data04 dataPacked04 222 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_222_a4 ?_
  refine accept mean04_222_a3 ?_
  refine accept mean04_222_b4 ?_
  refine accept mean04_222_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_223_a4 : check data04 dataPacked04 223 (Count.a4 223) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_223_a3 : check data04 dataPacked04 223 (Count.a3 223) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_223_b4 : check data04 dataPacked04 223 (Count.b4 223) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_223_b3 : check data04 dataPacked04 223 (Count.b3 223) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_223 : core data04 dataPacked04 223 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_223_a4 ?_
  refine accept mean04_223_a3 ?_
  refine accept mean04_223_b4 ?_
  refine accept mean04_223_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE04V216 : Segment data04 dataPacked04 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean04_216)
  (single mean04_217))
  (join 218 1 1
  (single mean04_218)
  (single mean04_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean04_220)
  (single mean04_221))
  (join 222 1 1
  (single mean04_222)
  (single mean04_223))))

end Reservations.Exterior.CertKernel.Ultra
