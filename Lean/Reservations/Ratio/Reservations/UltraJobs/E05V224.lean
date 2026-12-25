import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData05

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean05_224_a4 : check data05 dataPacked05 224 (Count.a4 224) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_224_a3 : check data05 dataPacked05 224 (Count.a3 224) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_224_b4 : check data05 dataPacked05 224 (Count.b4 224) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_224_b3 : check data05 dataPacked05 224 (Count.b3 224) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_224 : core data05 dataPacked05 224 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_224_a4 ?_
  refine accept mean05_224_a3 ?_
  refine accept mean05_224_b4 ?_
  refine accept mean05_224_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean05_225_a4 : check data05 dataPacked05 225 (Count.a4 225) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_225_a3 : check data05 dataPacked05 225 (Count.a3 225) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_225_b4 : check data05 dataPacked05 225 (Count.b4 225) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_225_b3 : check data05 dataPacked05 225 (Count.b3 225) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_225 : core data05 dataPacked05 225 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_225_a4 ?_
  refine accept mean05_225_a3 ?_
  refine accept mean05_225_b4 ?_
  refine accept mean05_225_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean05_226_a4 : check data05 dataPacked05 226 (Count.a4 226) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_226_a3 : check data05 dataPacked05 226 (Count.a3 226) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_226_b4 : check data05 dataPacked05 226 (Count.b4 226) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_226_b3 : check data05 dataPacked05 226 (Count.b3 226) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_226 : core data05 dataPacked05 226 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_226_a4 ?_
  refine accept mean05_226_a3 ?_
  refine accept mean05_226_b4 ?_
  refine accept mean05_226_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean05_227_a4 : check data05 dataPacked05 227 (Count.a4 227) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_227_a3 : check data05 dataPacked05 227 (Count.a3 227) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_227_b4 : check data05 dataPacked05 227 (Count.b4 227) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_227_b3 : check data05 dataPacked05 227 (Count.b3 227) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_227 : core data05 dataPacked05 227 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_227_a4 ?_
  refine accept mean05_227_a3 ?_
  refine accept mean05_227_b4 ?_
  refine accept mean05_227_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean05_228_a4 : check data05 dataPacked05 228 (Count.a4 228) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_228_a3 : check data05 dataPacked05 228 (Count.a3 228) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_228_b4 : check data05 dataPacked05 228 (Count.b4 228) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_228_b3 : check data05 dataPacked05 228 (Count.b3 228) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_228 : core data05 dataPacked05 228 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_228_a4 ?_
  refine accept mean05_228_a3 ?_
  refine accept mean05_228_b4 ?_
  refine accept mean05_228_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean05_229_a4 : check data05 dataPacked05 229 (Count.a4 229) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_229_a3 : check data05 dataPacked05 229 (Count.a3 229) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_229_b4 : check data05 dataPacked05 229 (Count.b4 229) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_229_b3 : check data05 dataPacked05 229 (Count.b3 229) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_229 : core data05 dataPacked05 229 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_229_a4 ?_
  refine accept mean05_229_a3 ?_
  refine accept mean05_229_b4 ?_
  refine accept mean05_229_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean05_230_a4 : check data05 dataPacked05 230 (Count.a4 230) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_230_a3 : check data05 dataPacked05 230 (Count.a3 230) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_230_b4 : check data05 dataPacked05 230 (Count.b4 230) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_230_b3 : check data05 dataPacked05 230 (Count.b3 230) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_230 : core data05 dataPacked05 230 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_230_a4 ?_
  refine accept mean05_230_a3 ?_
  refine accept mean05_230_b4 ?_
  refine accept mean05_230_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean05_231_a4 : check data05 dataPacked05 231 (Count.a4 231) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_231_a3 : check data05 dataPacked05 231 (Count.a3 231) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_231_b4 : check data05 dataPacked05 231 (Count.b4 231) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_231_b3 : check data05 dataPacked05 231 (Count.b3 231) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_231 : core data05 dataPacked05 231 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_231_a4 ?_
  refine accept mean05_231_a3 ?_
  refine accept mean05_231_b4 ?_
  refine accept mean05_231_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE05V224 : Segment data05 dataPacked05 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean05_224)
  (single mean05_225))
  (join 226 1 1
  (single mean05_226)
  (single mean05_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean05_228)
  (single mean05_229))
  (join 230 1 1
  (single mean05_230)
  (single mean05_231))))

end Reservations.Exterior.CertKernel.Ultra
