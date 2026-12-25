import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData04

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean04_256_a4 : check data04 dataPacked04 256 (Count.a4 256) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_256_a3 : check data04 dataPacked04 256 (Count.a3 256) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_256_b4 : check data04 dataPacked04 256 (Count.b4 256) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_256_b3 : check data04 dataPacked04 256 (Count.b3 256) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_256 : core data04 dataPacked04 256 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_256_a4 ?_
  refine accept mean04_256_a3 ?_
  refine accept mean04_256_b4 ?_
  refine accept mean04_256_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_257_a4 : check data04 dataPacked04 257 (Count.a4 257) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_257_a3 : check data04 dataPacked04 257 (Count.a3 257) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_257_b4 : check data04 dataPacked04 257 (Count.b4 257) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_257_b3 : check data04 dataPacked04 257 (Count.b3 257) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_257 : core data04 dataPacked04 257 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_257_a4 ?_
  refine accept mean04_257_a3 ?_
  refine accept mean04_257_b4 ?_
  refine accept mean04_257_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_258_a4 : check data04 dataPacked04 258 (Count.a4 258) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_258_a3 : check data04 dataPacked04 258 (Count.a3 258) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_258_b4 : check data04 dataPacked04 258 (Count.b4 258) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_258_b3 : check data04 dataPacked04 258 (Count.b3 258) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_258 : core data04 dataPacked04 258 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_258_a4 ?_
  refine accept mean04_258_a3 ?_
  refine accept mean04_258_b4 ?_
  refine accept mean04_258_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_259_a4 : check data04 dataPacked04 259 (Count.a4 259) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_259_a3 : check data04 dataPacked04 259 (Count.a3 259) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_259_b4 : check data04 dataPacked04 259 (Count.b4 259) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_259_b3 : check data04 dataPacked04 259 (Count.b3 259) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_259 : core data04 dataPacked04 259 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_259_a4 ?_
  refine accept mean04_259_a3 ?_
  refine accept mean04_259_b4 ?_
  refine accept mean04_259_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_260_a4 : check data04 dataPacked04 260 (Count.a4 260) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_260_a3 : check data04 dataPacked04 260 (Count.a3 260) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_260_b4 : check data04 dataPacked04 260 (Count.b4 260) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_260_b3 : check data04 dataPacked04 260 (Count.b3 260) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_260 : core data04 dataPacked04 260 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_260_a4 ?_
  refine accept mean04_260_a3 ?_
  refine accept mean04_260_b4 ?_
  refine accept mean04_260_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_261_a4 : check data04 dataPacked04 261 (Count.a4 261) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_261_a3 : check data04 dataPacked04 261 (Count.a3 261) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_261_b4 : check data04 dataPacked04 261 (Count.b4 261) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_261_b3 : check data04 dataPacked04 261 (Count.b3 261) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_261 : core data04 dataPacked04 261 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_261_a4 ?_
  refine accept mean04_261_a3 ?_
  refine accept mean04_261_b4 ?_
  refine accept mean04_261_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_262_a4 : check data04 dataPacked04 262 (Count.a4 262) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_262_a3 : check data04 dataPacked04 262 (Count.a3 262) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_262_b4 : check data04 dataPacked04 262 (Count.b4 262) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_262_b3 : check data04 dataPacked04 262 (Count.b3 262) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_262 : core data04 dataPacked04 262 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_262_a4 ?_
  refine accept mean04_262_a3 ?_
  refine accept mean04_262_b4 ?_
  refine accept mean04_262_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_263_a4 : check data04 dataPacked04 263 (Count.a4 263) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_263_a3 : check data04 dataPacked04 263 (Count.a3 263) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_263_b4 : check data04 dataPacked04 263 (Count.b4 263) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_263_b3 : check data04 dataPacked04 263 (Count.b3 263) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_263 : core data04 dataPacked04 263 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_263_a4 ?_
  refine accept mean04_263_a3 ?_
  refine accept mean04_263_b4 ?_
  refine accept mean04_263_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE04V256 : Segment data04 dataPacked04 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean04_256)
  (single mean04_257))
  (join 258 1 1
  (single mean04_258)
  (single mean04_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean04_260)
  (single mean04_261))
  (join 262 1 1
  (single mean04_262)
  (single mean04_263))))

end Reservations.Exterior.CertKernel.Ultra
