import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData06

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean06_192_a4 : check data06 dataPacked06 192 (Count.a4 192) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_192_a3 : check data06 dataPacked06 192 (Count.a3 192) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_192_a2 : check data06 dataPacked06 192 (Count.a2 192) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_192_b4 : check data06 dataPacked06 192 (Count.b4 192) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_192_b3 : check data06 dataPacked06 192 (Count.b3 192) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_192_b2 : check data06 dataPacked06 192 (Count.b2 192) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_192 : core data06 dataPacked06 192 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_192_a4 ?_
  refine accept mean06_192_a3 ?_
  refine accept mean06_192_a2 ?_
  refine accept mean06_192_b4 ?_
  refine accept mean06_192_b3 ?_
  refine accept mean06_192_b2 ?_
  simp

private theorem mean06_193_a4 : check data06 dataPacked06 193 (Count.a4 193) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_193_a3 : check data06 dataPacked06 193 (Count.a3 193) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_193_a2 : check data06 dataPacked06 193 (Count.a2 193) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_193_b4 : check data06 dataPacked06 193 (Count.b4 193) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_193_b3 : check data06 dataPacked06 193 (Count.b3 193) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_193_b2 : check data06 dataPacked06 193 (Count.b2 193) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_193 : core data06 dataPacked06 193 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_193_a4 ?_
  refine accept mean06_193_a3 ?_
  refine accept mean06_193_a2 ?_
  refine accept mean06_193_b4 ?_
  refine accept mean06_193_b3 ?_
  refine accept mean06_193_b2 ?_
  simp

private theorem mean06_194_a4 : check data06 dataPacked06 194 (Count.a4 194) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_194_a3 : check data06 dataPacked06 194 (Count.a3 194) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_194_a2 : check data06 dataPacked06 194 (Count.a2 194) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_194_b4 : check data06 dataPacked06 194 (Count.b4 194) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_194_b3 : check data06 dataPacked06 194 (Count.b3 194) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_194_b2 : check data06 dataPacked06 194 (Count.b2 194) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_194 : core data06 dataPacked06 194 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_194_a4 ?_
  refine accept mean06_194_a3 ?_
  refine accept mean06_194_a2 ?_
  refine accept mean06_194_b4 ?_
  refine accept mean06_194_b3 ?_
  refine accept mean06_194_b2 ?_
  simp

private theorem mean06_195_a4 : check data06 dataPacked06 195 (Count.a4 195) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_195_a3 : check data06 dataPacked06 195 (Count.a3 195) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_195_a2 : check data06 dataPacked06 195 (Count.a2 195) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_195_b4 : check data06 dataPacked06 195 (Count.b4 195) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_195_b3 : check data06 dataPacked06 195 (Count.b3 195) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_195_b2 : check data06 dataPacked06 195 (Count.b2 195) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_195 : core data06 dataPacked06 195 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_195_a4 ?_
  refine accept mean06_195_a3 ?_
  refine accept mean06_195_a2 ?_
  refine accept mean06_195_b4 ?_
  refine accept mean06_195_b3 ?_
  refine accept mean06_195_b2 ?_
  simp

private theorem mean06_196_a4 : check data06 dataPacked06 196 (Count.a4 196) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_196_a3 : check data06 dataPacked06 196 (Count.a3 196) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_196_a2 : check data06 dataPacked06 196 (Count.a2 196) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_196_b4 : check data06 dataPacked06 196 (Count.b4 196) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_196_b3 : check data06 dataPacked06 196 (Count.b3 196) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_196_b2 : check data06 dataPacked06 196 (Count.b2 196) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_196 : core data06 dataPacked06 196 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_196_a4 ?_
  refine accept mean06_196_a3 ?_
  refine accept mean06_196_a2 ?_
  refine accept mean06_196_b4 ?_
  refine accept mean06_196_b3 ?_
  refine accept mean06_196_b2 ?_
  simp

private theorem mean06_197_a4 : check data06 dataPacked06 197 (Count.a4 197) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_197_a3 : check data06 dataPacked06 197 (Count.a3 197) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_197_a2 : check data06 dataPacked06 197 (Count.a2 197) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_197_b4 : check data06 dataPacked06 197 (Count.b4 197) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_197_b3 : check data06 dataPacked06 197 (Count.b3 197) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_197_b2 : check data06 dataPacked06 197 (Count.b2 197) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_197 : core data06 dataPacked06 197 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_197_a4 ?_
  refine accept mean06_197_a3 ?_
  refine accept mean06_197_a2 ?_
  refine accept mean06_197_b4 ?_
  refine accept mean06_197_b3 ?_
  refine accept mean06_197_b2 ?_
  simp

private theorem mean06_198_a4 : check data06 dataPacked06 198 (Count.a4 198) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_198_a3 : check data06 dataPacked06 198 (Count.a3 198) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_198_a2 : check data06 dataPacked06 198 (Count.a2 198) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_198_b4 : check data06 dataPacked06 198 (Count.b4 198) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_198_b3 : check data06 dataPacked06 198 (Count.b3 198) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_198_b2 : check data06 dataPacked06 198 (Count.b2 198) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_198 : core data06 dataPacked06 198 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_198_a4 ?_
  refine accept mean06_198_a3 ?_
  refine accept mean06_198_a2 ?_
  refine accept mean06_198_b4 ?_
  refine accept mean06_198_b3 ?_
  refine accept mean06_198_b2 ?_
  simp

private theorem mean06_199_a4 : check data06 dataPacked06 199 (Count.a4 199) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_199_a3 : check data06 dataPacked06 199 (Count.a3 199) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_199_a2 : check data06 dataPacked06 199 (Count.a2 199) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_199_b4 : check data06 dataPacked06 199 (Count.b4 199) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_199_b3 : check data06 dataPacked06 199 (Count.b3 199) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_199_b2 : check data06 dataPacked06 199 (Count.b2 199) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_199 : core data06 dataPacked06 199 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_199_a4 ?_
  refine accept mean06_199_a3 ?_
  refine accept mean06_199_a2 ?_
  refine accept mean06_199_b4 ?_
  refine accept mean06_199_b3 ?_
  refine accept mean06_199_b2 ?_
  simp

theorem spanE06V192 : Segment data06 dataPacked06 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean06_192)
  (single mean06_193))
  (join 194 1 1
  (single mean06_194)
  (single mean06_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean06_196)
  (single mean06_197))
  (join 198 1 1
  (single mean06_198)
  (single mean06_199))))

end Reservations.Exterior.CertKernel.Ultra
