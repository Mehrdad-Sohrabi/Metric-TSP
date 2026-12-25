import Reservations.Numeric.E11V192
import Reservations.Numeric.E11V200
import Reservations.Numeric.E11V208
import Reservations.Numeric.E11V216
import Reservations.Numeric.E11V224
import Reservations.Numeric.E11V232
import Reservations.Numeric.E11V240
import Reservations.Numeric.E11V248
import Reservations.Numeric.E11V256
import Reservations.UltraData11
import Reservations.UltraPairing
import Reservations.UltraSegments

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean11_192_a4 : check data11 dataPacked11 192 (Count.a4 192) = true := numeric_to_check (Count.a4 192) Numeric.ok_11_192_a4 (by decide +kernel) (by rfl)
private theorem mean11_192_a3 : check data11 dataPacked11 192 (Count.a3 192) = true := numeric_to_check (Count.a3 192) Numeric.ok_11_192_a3 (by decide +kernel) (by rfl)
private theorem mean11_192_a2 : check data11 dataPacked11 192 (Count.a2 192) = true := numeric_to_check (Count.a2 192) Numeric.ok_11_192_a2 (by decide +kernel) (by rfl)
private theorem mean11_192_b4 : check data11 dataPacked11 192 (Count.b4 192) = true := numeric_to_check (Count.b4 192) Numeric.ok_11_192_b4 (by decide +kernel) (by rfl)
private theorem mean11_192_b3 : check data11 dataPacked11 192 (Count.b3 192) = true := numeric_to_check (Count.b3 192) Numeric.ok_11_192_b3 (by decide +kernel) (by rfl)
private theorem mean11_192_b2 : check data11 dataPacked11 192 (Count.b2 192) = true := numeric_to_check (Count.b2 192) Numeric.ok_11_192_b2 (by decide +kernel) (by rfl)

private theorem mean11_192 : core data11 dataPacked11 192 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_192_a4 ?_
  refine accept mean11_192_a3 ?_
  refine accept mean11_192_a2 ?_
  refine accept mean11_192_b4 ?_
  refine accept mean11_192_b3 ?_
  refine accept mean11_192_b2 ?_
  simp

private theorem mean11_193_a4 : check data11 dataPacked11 193 (Count.a4 193) = true := numeric_to_check (Count.a4 193) Numeric.ok_11_193_a4 (by decide +kernel) (by rfl)
private theorem mean11_193_a3 : check data11 dataPacked11 193 (Count.a3 193) = true := numeric_to_check (Count.a3 193) Numeric.ok_11_193_a3 (by decide +kernel) (by rfl)
private theorem mean11_193_a2 : check data11 dataPacked11 193 (Count.a2 193) = true := numeric_to_check (Count.a2 193) Numeric.ok_11_193_a2 (by decide +kernel) (by rfl)
private theorem mean11_193_b4 : check data11 dataPacked11 193 (Count.b4 193) = true := numeric_to_check (Count.b4 193) Numeric.ok_11_193_b4 (by decide +kernel) (by rfl)
private theorem mean11_193_b3 : check data11 dataPacked11 193 (Count.b3 193) = true := numeric_to_check (Count.b3 193) Numeric.ok_11_193_b3 (by decide +kernel) (by rfl)
private theorem mean11_193_b2 : check data11 dataPacked11 193 (Count.b2 193) = true := numeric_to_check (Count.b2 193) Numeric.ok_11_193_b2 (by decide +kernel) (by rfl)

private theorem mean11_193 : core data11 dataPacked11 193 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_193_a4 ?_
  refine accept mean11_193_a3 ?_
  refine accept mean11_193_a2 ?_
  refine accept mean11_193_b4 ?_
  refine accept mean11_193_b3 ?_
  refine accept mean11_193_b2 ?_
  simp

private theorem mean11_194_a4 : check data11 dataPacked11 194 (Count.a4 194) = true := numeric_to_check (Count.a4 194) Numeric.ok_11_194_a4 (by decide +kernel) (by rfl)
private theorem mean11_194_a3 : check data11 dataPacked11 194 (Count.a3 194) = true := numeric_to_check (Count.a3 194) Numeric.ok_11_194_a3 (by decide +kernel) (by rfl)
private theorem mean11_194_a2 : check data11 dataPacked11 194 (Count.a2 194) = true := numeric_to_check (Count.a2 194) Numeric.ok_11_194_a2 (by decide +kernel) (by rfl)
private theorem mean11_194_b4 : check data11 dataPacked11 194 (Count.b4 194) = true := numeric_to_check (Count.b4 194) Numeric.ok_11_194_b4 (by decide +kernel) (by rfl)
private theorem mean11_194_b3 : check data11 dataPacked11 194 (Count.b3 194) = true := numeric_to_check (Count.b3 194) Numeric.ok_11_194_b3 (by decide +kernel) (by rfl)
private theorem mean11_194_b2 : check data11 dataPacked11 194 (Count.b2 194) = true := numeric_to_check (Count.b2 194) Numeric.ok_11_194_b2 (by decide +kernel) (by rfl)

private theorem mean11_194 : core data11 dataPacked11 194 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_194_a4 ?_
  refine accept mean11_194_a3 ?_
  refine accept mean11_194_a2 ?_
  refine accept mean11_194_b4 ?_
  refine accept mean11_194_b3 ?_
  refine accept mean11_194_b2 ?_
  simp

private theorem mean11_195_a4 : check data11 dataPacked11 195 (Count.a4 195) = true := numeric_to_check (Count.a4 195) Numeric.ok_11_195_a4 (by decide +kernel) (by rfl)
private theorem mean11_195_a3 : check data11 dataPacked11 195 (Count.a3 195) = true := numeric_to_check (Count.a3 195) Numeric.ok_11_195_a3 (by decide +kernel) (by rfl)
private theorem mean11_195_a2 : check data11 dataPacked11 195 (Count.a2 195) = true := numeric_to_check (Count.a2 195) Numeric.ok_11_195_a2 (by decide +kernel) (by rfl)
private theorem mean11_195_b4 : check data11 dataPacked11 195 (Count.b4 195) = true := numeric_to_check (Count.b4 195) Numeric.ok_11_195_b4 (by decide +kernel) (by rfl)
private theorem mean11_195_b3 : check data11 dataPacked11 195 (Count.b3 195) = true := numeric_to_check (Count.b3 195) Numeric.ok_11_195_b3 (by decide +kernel) (by rfl)
private theorem mean11_195_b2 : check data11 dataPacked11 195 (Count.b2 195) = true := numeric_to_check (Count.b2 195) Numeric.ok_11_195_b2 (by decide +kernel) (by rfl)

private theorem mean11_195 : core data11 dataPacked11 195 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_195_a4 ?_
  refine accept mean11_195_a3 ?_
  refine accept mean11_195_a2 ?_
  refine accept mean11_195_b4 ?_
  refine accept mean11_195_b3 ?_
  refine accept mean11_195_b2 ?_
  simp

private theorem mean11_196_a4 : check data11 dataPacked11 196 (Count.a4 196) = true := numeric_to_check (Count.a4 196) Numeric.ok_11_196_a4 (by decide +kernel) (by rfl)
private theorem mean11_196_a3 : check data11 dataPacked11 196 (Count.a3 196) = true := numeric_to_check (Count.a3 196) Numeric.ok_11_196_a3 (by decide +kernel) (by rfl)
private theorem mean11_196_a2 : check data11 dataPacked11 196 (Count.a2 196) = true := numeric_to_check (Count.a2 196) Numeric.ok_11_196_a2 (by decide +kernel) (by rfl)
private theorem mean11_196_b4 : check data11 dataPacked11 196 (Count.b4 196) = true := numeric_to_check (Count.b4 196) Numeric.ok_11_196_b4 (by decide +kernel) (by rfl)
private theorem mean11_196_b3 : check data11 dataPacked11 196 (Count.b3 196) = true := numeric_to_check (Count.b3 196) Numeric.ok_11_196_b3 (by decide +kernel) (by rfl)
private theorem mean11_196_b2 : check data11 dataPacked11 196 (Count.b2 196) = true := numeric_to_check (Count.b2 196) Numeric.ok_11_196_b2 (by decide +kernel) (by rfl)

private theorem mean11_196 : core data11 dataPacked11 196 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_196_a4 ?_
  refine accept mean11_196_a3 ?_
  refine accept mean11_196_a2 ?_
  refine accept mean11_196_b4 ?_
  refine accept mean11_196_b3 ?_
  refine accept mean11_196_b2 ?_
  simp

private theorem mean11_197_a4 : check data11 dataPacked11 197 (Count.a4 197) = true := numeric_to_check (Count.a4 197) Numeric.ok_11_197_a4 (by decide +kernel) (by rfl)
private theorem mean11_197_a3 : check data11 dataPacked11 197 (Count.a3 197) = true := numeric_to_check (Count.a3 197) Numeric.ok_11_197_a3 (by decide +kernel) (by rfl)
private theorem mean11_197_a2 : check data11 dataPacked11 197 (Count.a2 197) = true := numeric_to_check (Count.a2 197) Numeric.ok_11_197_a2 (by decide +kernel) (by rfl)
private theorem mean11_197_b4 : check data11 dataPacked11 197 (Count.b4 197) = true := numeric_to_check (Count.b4 197) Numeric.ok_11_197_b4 (by decide +kernel) (by rfl)
private theorem mean11_197_b3 : check data11 dataPacked11 197 (Count.b3 197) = true := numeric_to_check (Count.b3 197) Numeric.ok_11_197_b3 (by decide +kernel) (by rfl)
private theorem mean11_197_b2 : check data11 dataPacked11 197 (Count.b2 197) = true := numeric_to_check (Count.b2 197) Numeric.ok_11_197_b2 (by decide +kernel) (by rfl)

private theorem mean11_197 : core data11 dataPacked11 197 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_197_a4 ?_
  refine accept mean11_197_a3 ?_
  refine accept mean11_197_a2 ?_
  refine accept mean11_197_b4 ?_
  refine accept mean11_197_b3 ?_
  refine accept mean11_197_b2 ?_
  simp

private theorem mean11_198_a4 : check data11 dataPacked11 198 (Count.a4 198) = true := numeric_to_check (Count.a4 198) Numeric.ok_11_198_a4 (by decide +kernel) (by rfl)
private theorem mean11_198_a3 : check data11 dataPacked11 198 (Count.a3 198) = true := numeric_to_check (Count.a3 198) Numeric.ok_11_198_a3 (by decide +kernel) (by rfl)
private theorem mean11_198_a2 : check data11 dataPacked11 198 (Count.a2 198) = true := numeric_to_check (Count.a2 198) Numeric.ok_11_198_a2 (by decide +kernel) (by rfl)
private theorem mean11_198_b4 : check data11 dataPacked11 198 (Count.b4 198) = true := numeric_to_check (Count.b4 198) Numeric.ok_11_198_b4 (by decide +kernel) (by rfl)
private theorem mean11_198_b3 : check data11 dataPacked11 198 (Count.b3 198) = true := numeric_to_check (Count.b3 198) Numeric.ok_11_198_b3 (by decide +kernel) (by rfl)
private theorem mean11_198_b2 : check data11 dataPacked11 198 (Count.b2 198) = true := numeric_to_check (Count.b2 198) Numeric.ok_11_198_b2 (by decide +kernel) (by rfl)

private theorem mean11_198 : core data11 dataPacked11 198 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_198_a4 ?_
  refine accept mean11_198_a3 ?_
  refine accept mean11_198_a2 ?_
  refine accept mean11_198_b4 ?_
  refine accept mean11_198_b3 ?_
  refine accept mean11_198_b2 ?_
  simp

private theorem mean11_199_a4 : check data11 dataPacked11 199 (Count.a4 199) = true := numeric_to_check (Count.a4 199) Numeric.ok_11_199_a4 (by decide +kernel) (by rfl)
private theorem mean11_199_a3 : check data11 dataPacked11 199 (Count.a3 199) = true := numeric_to_check (Count.a3 199) Numeric.ok_11_199_a3 (by decide +kernel) (by rfl)
private theorem mean11_199_a2 : check data11 dataPacked11 199 (Count.a2 199) = true := numeric_to_check (Count.a2 199) Numeric.ok_11_199_a2 (by decide +kernel) (by rfl)
private theorem mean11_199_b4 : check data11 dataPacked11 199 (Count.b4 199) = true := numeric_to_check (Count.b4 199) Numeric.ok_11_199_b4 (by decide +kernel) (by rfl)
private theorem mean11_199_b3 : check data11 dataPacked11 199 (Count.b3 199) = true := numeric_to_check (Count.b3 199) Numeric.ok_11_199_b3 (by decide +kernel) (by rfl)
private theorem mean11_199_b2 : check data11 dataPacked11 199 (Count.b2 199) = true := numeric_to_check (Count.b2 199) Numeric.ok_11_199_b2 (by decide +kernel) (by rfl)

private theorem mean11_199 : core data11 dataPacked11 199 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_199_a4 ?_
  refine accept mean11_199_a3 ?_
  refine accept mean11_199_a2 ?_
  refine accept mean11_199_b4 ?_
  refine accept mean11_199_b3 ?_
  refine accept mean11_199_b2 ?_
  simp

theorem spanE11V192 : Segment data11 dataPacked11 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean11_192)
  (single mean11_193))
  (join 194 1 1
  (single mean11_194)
  (single mean11_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean11_196)
  (single mean11_197))
  (join 198 1 1
  (single mean11_198)
  (single mean11_199))))


private theorem mean11_200_a4 : check data11 dataPacked11 200 (Count.a4 200) = true := numeric_to_check (Count.a4 200) Numeric.ok_11_200_a4 (by decide +kernel) (by rfl)
private theorem mean11_200_a3 : check data11 dataPacked11 200 (Count.a3 200) = true := numeric_to_check (Count.a3 200) Numeric.ok_11_200_a3 (by decide +kernel) (by rfl)
private theorem mean11_200_b4 : check data11 dataPacked11 200 (Count.b4 200) = true := numeric_to_check (Count.b4 200) Numeric.ok_11_200_b4 (by decide +kernel) (by rfl)
private theorem mean11_200_b3 : check data11 dataPacked11 200 (Count.b3 200) = true := numeric_to_check (Count.b3 200) Numeric.ok_11_200_b3 (by decide +kernel) (by rfl)

private theorem mean11_200 : core data11 dataPacked11 200 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_200_a4 ?_
  refine accept mean11_200_a3 ?_
  refine accept mean11_200_b4 ?_
  refine accept mean11_200_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_201_a4 : check data11 dataPacked11 201 (Count.a4 201) = true := numeric_to_check (Count.a4 201) Numeric.ok_11_201_a4 (by decide +kernel) (by rfl)
private theorem mean11_201_a3 : check data11 dataPacked11 201 (Count.a3 201) = true := numeric_to_check (Count.a3 201) Numeric.ok_11_201_a3 (by decide +kernel) (by rfl)
private theorem mean11_201_b4 : check data11 dataPacked11 201 (Count.b4 201) = true := numeric_to_check (Count.b4 201) Numeric.ok_11_201_b4 (by decide +kernel) (by rfl)
private theorem mean11_201_b3 : check data11 dataPacked11 201 (Count.b3 201) = true := numeric_to_check (Count.b3 201) Numeric.ok_11_201_b3 (by decide +kernel) (by rfl)

private theorem mean11_201 : core data11 dataPacked11 201 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_201_a4 ?_
  refine accept mean11_201_a3 ?_
  refine accept mean11_201_b4 ?_
  refine accept mean11_201_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_202_a4 : check data11 dataPacked11 202 (Count.a4 202) = true := numeric_to_check (Count.a4 202) Numeric.ok_11_202_a4 (by decide +kernel) (by rfl)
private theorem mean11_202_a3 : check data11 dataPacked11 202 (Count.a3 202) = true := numeric_to_check (Count.a3 202) Numeric.ok_11_202_a3 (by decide +kernel) (by rfl)
private theorem mean11_202_b4 : check data11 dataPacked11 202 (Count.b4 202) = true := numeric_to_check (Count.b4 202) Numeric.ok_11_202_b4 (by decide +kernel) (by rfl)
private theorem mean11_202_b3 : check data11 dataPacked11 202 (Count.b3 202) = true := numeric_to_check (Count.b3 202) Numeric.ok_11_202_b3 (by decide +kernel) (by rfl)

private theorem mean11_202 : core data11 dataPacked11 202 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_202_a4 ?_
  refine accept mean11_202_a3 ?_
  refine accept mean11_202_b4 ?_
  refine accept mean11_202_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_203_a4 : check data11 dataPacked11 203 (Count.a4 203) = true := numeric_to_check (Count.a4 203) Numeric.ok_11_203_a4 (by decide +kernel) (by rfl)
private theorem mean11_203_a3 : check data11 dataPacked11 203 (Count.a3 203) = true := numeric_to_check (Count.a3 203) Numeric.ok_11_203_a3 (by decide +kernel) (by rfl)
private theorem mean11_203_b4 : check data11 dataPacked11 203 (Count.b4 203) = true := numeric_to_check (Count.b4 203) Numeric.ok_11_203_b4 (by decide +kernel) (by rfl)
private theorem mean11_203_b3 : check data11 dataPacked11 203 (Count.b3 203) = true := numeric_to_check (Count.b3 203) Numeric.ok_11_203_b3 (by decide +kernel) (by rfl)

private theorem mean11_203 : core data11 dataPacked11 203 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_203_a4 ?_
  refine accept mean11_203_a3 ?_
  refine accept mean11_203_b4 ?_
  refine accept mean11_203_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_204_a4 : check data11 dataPacked11 204 (Count.a4 204) = true := numeric_to_check (Count.a4 204) Numeric.ok_11_204_a4 (by decide +kernel) (by rfl)
private theorem mean11_204_a3 : check data11 dataPacked11 204 (Count.a3 204) = true := numeric_to_check (Count.a3 204) Numeric.ok_11_204_a3 (by decide +kernel) (by rfl)
private theorem mean11_204_b4 : check data11 dataPacked11 204 (Count.b4 204) = true := numeric_to_check (Count.b4 204) Numeric.ok_11_204_b4 (by decide +kernel) (by rfl)
private theorem mean11_204_b3 : check data11 dataPacked11 204 (Count.b3 204) = true := numeric_to_check (Count.b3 204) Numeric.ok_11_204_b3 (by decide +kernel) (by rfl)

private theorem mean11_204 : core data11 dataPacked11 204 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_204_a4 ?_
  refine accept mean11_204_a3 ?_
  refine accept mean11_204_b4 ?_
  refine accept mean11_204_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_205_a4 : check data11 dataPacked11 205 (Count.a4 205) = true := numeric_to_check (Count.a4 205) Numeric.ok_11_205_a4 (by decide +kernel) (by rfl)
private theorem mean11_205_a3 : check data11 dataPacked11 205 (Count.a3 205) = true := numeric_to_check (Count.a3 205) Numeric.ok_11_205_a3 (by decide +kernel) (by rfl)
private theorem mean11_205_b4 : check data11 dataPacked11 205 (Count.b4 205) = true := numeric_to_check (Count.b4 205) Numeric.ok_11_205_b4 (by decide +kernel) (by rfl)
private theorem mean11_205_b3 : check data11 dataPacked11 205 (Count.b3 205) = true := numeric_to_check (Count.b3 205) Numeric.ok_11_205_b3 (by decide +kernel) (by rfl)

private theorem mean11_205 : core data11 dataPacked11 205 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_205_a4 ?_
  refine accept mean11_205_a3 ?_
  refine accept mean11_205_b4 ?_
  refine accept mean11_205_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_206_a4 : check data11 dataPacked11 206 (Count.a4 206) = true := numeric_to_check (Count.a4 206) Numeric.ok_11_206_a4 (by decide +kernel) (by rfl)
private theorem mean11_206_a3 : check data11 dataPacked11 206 (Count.a3 206) = true := numeric_to_check (Count.a3 206) Numeric.ok_11_206_a3 (by decide +kernel) (by rfl)
private theorem mean11_206_b4 : check data11 dataPacked11 206 (Count.b4 206) = true := numeric_to_check (Count.b4 206) Numeric.ok_11_206_b4 (by decide +kernel) (by rfl)
private theorem mean11_206_b3 : check data11 dataPacked11 206 (Count.b3 206) = true := numeric_to_check (Count.b3 206) Numeric.ok_11_206_b3 (by decide +kernel) (by rfl)

private theorem mean11_206 : core data11 dataPacked11 206 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_206_a4 ?_
  refine accept mean11_206_a3 ?_
  refine accept mean11_206_b4 ?_
  refine accept mean11_206_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_207_a4 : check data11 dataPacked11 207 (Count.a4 207) = true := numeric_to_check (Count.a4 207) Numeric.ok_11_207_a4 (by decide +kernel) (by rfl)
private theorem mean11_207_a3 : check data11 dataPacked11 207 (Count.a3 207) = true := numeric_to_check (Count.a3 207) Numeric.ok_11_207_a3 (by decide +kernel) (by rfl)
private theorem mean11_207_b4 : check data11 dataPacked11 207 (Count.b4 207) = true := numeric_to_check (Count.b4 207) Numeric.ok_11_207_b4 (by decide +kernel) (by rfl)
private theorem mean11_207_b3 : check data11 dataPacked11 207 (Count.b3 207) = true := numeric_to_check (Count.b3 207) Numeric.ok_11_207_b3 (by decide +kernel) (by rfl)

private theorem mean11_207 : core data11 dataPacked11 207 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_207_a4 ?_
  refine accept mean11_207_a3 ?_
  refine accept mean11_207_b4 ?_
  refine accept mean11_207_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE11V200 : Segment data11 dataPacked11 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean11_200)
  (single mean11_201))
  (join 202 1 1
  (single mean11_202)
  (single mean11_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean11_204)
  (single mean11_205))
  (join 206 1 1
  (single mean11_206)
  (single mean11_207))))


private theorem mean11_208_a4 : check data11 dataPacked11 208 (Count.a4 208) = true := numeric_to_check (Count.a4 208) Numeric.ok_11_208_a4 (by decide +kernel) (by rfl)
private theorem mean11_208_a3 : check data11 dataPacked11 208 (Count.a3 208) = true := numeric_to_check (Count.a3 208) Numeric.ok_11_208_a3 (by decide +kernel) (by rfl)
private theorem mean11_208_b4 : check data11 dataPacked11 208 (Count.b4 208) = true := numeric_to_check (Count.b4 208) Numeric.ok_11_208_b4 (by decide +kernel) (by rfl)
private theorem mean11_208_b3 : check data11 dataPacked11 208 (Count.b3 208) = true := numeric_to_check (Count.b3 208) Numeric.ok_11_208_b3 (by decide +kernel) (by rfl)

private theorem mean11_208 : core data11 dataPacked11 208 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_208_a4 ?_
  refine accept mean11_208_a3 ?_
  refine accept mean11_208_b4 ?_
  refine accept mean11_208_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_209_a4 : check data11 dataPacked11 209 (Count.a4 209) = true := numeric_to_check (Count.a4 209) Numeric.ok_11_209_a4 (by decide +kernel) (by rfl)
private theorem mean11_209_a3 : check data11 dataPacked11 209 (Count.a3 209) = true := numeric_to_check (Count.a3 209) Numeric.ok_11_209_a3 (by decide +kernel) (by rfl)
private theorem mean11_209_b4 : check data11 dataPacked11 209 (Count.b4 209) = true := numeric_to_check (Count.b4 209) Numeric.ok_11_209_b4 (by decide +kernel) (by rfl)
private theorem mean11_209_b3 : check data11 dataPacked11 209 (Count.b3 209) = true := numeric_to_check (Count.b3 209) Numeric.ok_11_209_b3 (by decide +kernel) (by rfl)

private theorem mean11_209 : core data11 dataPacked11 209 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_209_a4 ?_
  refine accept mean11_209_a3 ?_
  refine accept mean11_209_b4 ?_
  refine accept mean11_209_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_210_a4 : check data11 dataPacked11 210 (Count.a4 210) = true := numeric_to_check (Count.a4 210) Numeric.ok_11_210_a4 (by decide +kernel) (by rfl)
private theorem mean11_210_a3 : check data11 dataPacked11 210 (Count.a3 210) = true := numeric_to_check (Count.a3 210) Numeric.ok_11_210_a3 (by decide +kernel) (by rfl)
private theorem mean11_210_b4 : check data11 dataPacked11 210 (Count.b4 210) = true := numeric_to_check (Count.b4 210) Numeric.ok_11_210_b4 (by decide +kernel) (by rfl)
private theorem mean11_210_b3 : check data11 dataPacked11 210 (Count.b3 210) = true := numeric_to_check (Count.b3 210) Numeric.ok_11_210_b3 (by decide +kernel) (by rfl)

private theorem mean11_210 : core data11 dataPacked11 210 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_210_a4 ?_
  refine accept mean11_210_a3 ?_
  refine accept mean11_210_b4 ?_
  refine accept mean11_210_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_211_a4 : check data11 dataPacked11 211 (Count.a4 211) = true := numeric_to_check (Count.a4 211) Numeric.ok_11_211_a4 (by decide +kernel) (by rfl)
private theorem mean11_211_a3 : check data11 dataPacked11 211 (Count.a3 211) = true := numeric_to_check (Count.a3 211) Numeric.ok_11_211_a3 (by decide +kernel) (by rfl)
private theorem mean11_211_b4 : check data11 dataPacked11 211 (Count.b4 211) = true := numeric_to_check (Count.b4 211) Numeric.ok_11_211_b4 (by decide +kernel) (by rfl)
private theorem mean11_211_b3 : check data11 dataPacked11 211 (Count.b3 211) = true := numeric_to_check (Count.b3 211) Numeric.ok_11_211_b3 (by decide +kernel) (by rfl)

private theorem mean11_211 : core data11 dataPacked11 211 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_211_a4 ?_
  refine accept mean11_211_a3 ?_
  refine accept mean11_211_b4 ?_
  refine accept mean11_211_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_212_a4 : check data11 dataPacked11 212 (Count.a4 212) = true := numeric_to_check (Count.a4 212) Numeric.ok_11_212_a4 (by decide +kernel) (by rfl)
private theorem mean11_212_a3 : check data11 dataPacked11 212 (Count.a3 212) = true := numeric_to_check (Count.a3 212) Numeric.ok_11_212_a3 (by decide +kernel) (by rfl)
private theorem mean11_212_b4 : check data11 dataPacked11 212 (Count.b4 212) = true := numeric_to_check (Count.b4 212) Numeric.ok_11_212_b4 (by decide +kernel) (by rfl)
private theorem mean11_212_b3 : check data11 dataPacked11 212 (Count.b3 212) = true := numeric_to_check (Count.b3 212) Numeric.ok_11_212_b3 (by decide +kernel) (by rfl)

private theorem mean11_212 : core data11 dataPacked11 212 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_212_a4 ?_
  refine accept mean11_212_a3 ?_
  refine accept mean11_212_b4 ?_
  refine accept mean11_212_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_213_a4 : check data11 dataPacked11 213 (Count.a4 213) = true := numeric_to_check (Count.a4 213) Numeric.ok_11_213_a4 (by decide +kernel) (by rfl)
private theorem mean11_213_a3 : check data11 dataPacked11 213 (Count.a3 213) = true := numeric_to_check (Count.a3 213) Numeric.ok_11_213_a3 (by decide +kernel) (by rfl)
private theorem mean11_213_b4 : check data11 dataPacked11 213 (Count.b4 213) = true := numeric_to_check (Count.b4 213) Numeric.ok_11_213_b4 (by decide +kernel) (by rfl)
private theorem mean11_213_b3 : check data11 dataPacked11 213 (Count.b3 213) = true := numeric_to_check (Count.b3 213) Numeric.ok_11_213_b3 (by decide +kernel) (by rfl)

private theorem mean11_213 : core data11 dataPacked11 213 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_213_a4 ?_
  refine accept mean11_213_a3 ?_
  refine accept mean11_213_b4 ?_
  refine accept mean11_213_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_214_a4 : check data11 dataPacked11 214 (Count.a4 214) = true := numeric_to_check (Count.a4 214) Numeric.ok_11_214_a4 (by decide +kernel) (by rfl)
private theorem mean11_214_a3 : check data11 dataPacked11 214 (Count.a3 214) = true := numeric_to_check (Count.a3 214) Numeric.ok_11_214_a3 (by decide +kernel) (by rfl)
private theorem mean11_214_b4 : check data11 dataPacked11 214 (Count.b4 214) = true := numeric_to_check (Count.b4 214) Numeric.ok_11_214_b4 (by decide +kernel) (by rfl)
private theorem mean11_214_b3 : check data11 dataPacked11 214 (Count.b3 214) = true := numeric_to_check (Count.b3 214) Numeric.ok_11_214_b3 (by decide +kernel) (by rfl)

private theorem mean11_214 : core data11 dataPacked11 214 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_214_a4 ?_
  refine accept mean11_214_a3 ?_
  refine accept mean11_214_b4 ?_
  refine accept mean11_214_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_215_a4 : check data11 dataPacked11 215 (Count.a4 215) = true := numeric_to_check (Count.a4 215) Numeric.ok_11_215_a4 (by decide +kernel) (by rfl)
private theorem mean11_215_a3 : check data11 dataPacked11 215 (Count.a3 215) = true := numeric_to_check (Count.a3 215) Numeric.ok_11_215_a3 (by decide +kernel) (by rfl)
private theorem mean11_215_b4 : check data11 dataPacked11 215 (Count.b4 215) = true := numeric_to_check (Count.b4 215) Numeric.ok_11_215_b4 (by decide +kernel) (by rfl)
private theorem mean11_215_b3 : check data11 dataPacked11 215 (Count.b3 215) = true := numeric_to_check (Count.b3 215) Numeric.ok_11_215_b3 (by decide +kernel) (by rfl)

private theorem mean11_215 : core data11 dataPacked11 215 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_215_a4 ?_
  refine accept mean11_215_a3 ?_
  refine accept mean11_215_b4 ?_
  refine accept mean11_215_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE11V208 : Segment data11 dataPacked11 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean11_208)
  (single mean11_209))
  (join 210 1 1
  (single mean11_210)
  (single mean11_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean11_212)
  (single mean11_213))
  (join 214 1 1
  (single mean11_214)
  (single mean11_215))))


private theorem mean11_216_a4 : check data11 dataPacked11 216 (Count.a4 216) = true := numeric_to_check (Count.a4 216) Numeric.ok_11_216_a4 (by decide +kernel) (by rfl)
private theorem mean11_216_a3 : check data11 dataPacked11 216 (Count.a3 216) = true := numeric_to_check (Count.a3 216) Numeric.ok_11_216_a3 (by decide +kernel) (by rfl)
private theorem mean11_216_b4 : check data11 dataPacked11 216 (Count.b4 216) = true := numeric_to_check (Count.b4 216) Numeric.ok_11_216_b4 (by decide +kernel) (by rfl)
private theorem mean11_216_b3 : check data11 dataPacked11 216 (Count.b3 216) = true := numeric_to_check (Count.b3 216) Numeric.ok_11_216_b3 (by decide +kernel) (by rfl)

private theorem mean11_216 : core data11 dataPacked11 216 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_216_a4 ?_
  refine accept mean11_216_a3 ?_
  refine accept mean11_216_b4 ?_
  refine accept mean11_216_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_217_a4 : check data11 dataPacked11 217 (Count.a4 217) = true := numeric_to_check (Count.a4 217) Numeric.ok_11_217_a4 (by decide +kernel) (by rfl)
private theorem mean11_217_a3 : check data11 dataPacked11 217 (Count.a3 217) = true := numeric_to_check (Count.a3 217) Numeric.ok_11_217_a3 (by decide +kernel) (by rfl)
private theorem mean11_217_b4 : check data11 dataPacked11 217 (Count.b4 217) = true := numeric_to_check (Count.b4 217) Numeric.ok_11_217_b4 (by decide +kernel) (by rfl)
private theorem mean11_217_b3 : check data11 dataPacked11 217 (Count.b3 217) = true := numeric_to_check (Count.b3 217) Numeric.ok_11_217_b3 (by decide +kernel) (by rfl)

private theorem mean11_217 : core data11 dataPacked11 217 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_217_a4 ?_
  refine accept mean11_217_a3 ?_
  refine accept mean11_217_b4 ?_
  refine accept mean11_217_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_218_a4 : check data11 dataPacked11 218 (Count.a4 218) = true := numeric_to_check (Count.a4 218) Numeric.ok_11_218_a4 (by decide +kernel) (by rfl)
private theorem mean11_218_a3 : check data11 dataPacked11 218 (Count.a3 218) = true := numeric_to_check (Count.a3 218) Numeric.ok_11_218_a3 (by decide +kernel) (by rfl)
private theorem mean11_218_b4 : check data11 dataPacked11 218 (Count.b4 218) = true := numeric_to_check (Count.b4 218) Numeric.ok_11_218_b4 (by decide +kernel) (by rfl)
private theorem mean11_218_b3 : check data11 dataPacked11 218 (Count.b3 218) = true := numeric_to_check (Count.b3 218) Numeric.ok_11_218_b3 (by decide +kernel) (by rfl)

private theorem mean11_218 : core data11 dataPacked11 218 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_218_a4 ?_
  refine accept mean11_218_a3 ?_
  refine accept mean11_218_b4 ?_
  refine accept mean11_218_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_219_a4 : check data11 dataPacked11 219 (Count.a4 219) = true := numeric_to_check (Count.a4 219) Numeric.ok_11_219_a4 (by decide +kernel) (by rfl)
private theorem mean11_219_a3 : check data11 dataPacked11 219 (Count.a3 219) = true := numeric_to_check (Count.a3 219) Numeric.ok_11_219_a3 (by decide +kernel) (by rfl)
private theorem mean11_219_b4 : check data11 dataPacked11 219 (Count.b4 219) = true := numeric_to_check (Count.b4 219) Numeric.ok_11_219_b4 (by decide +kernel) (by rfl)
private theorem mean11_219_b3 : check data11 dataPacked11 219 (Count.b3 219) = true := numeric_to_check (Count.b3 219) Numeric.ok_11_219_b3 (by decide +kernel) (by rfl)

private theorem mean11_219 : core data11 dataPacked11 219 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_219_a4 ?_
  refine accept mean11_219_a3 ?_
  refine accept mean11_219_b4 ?_
  refine accept mean11_219_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_220_a4 : check data11 dataPacked11 220 (Count.a4 220) = true := numeric_to_check (Count.a4 220) Numeric.ok_11_220_a4 (by decide +kernel) (by rfl)
private theorem mean11_220_a3 : check data11 dataPacked11 220 (Count.a3 220) = true := numeric_to_check (Count.a3 220) Numeric.ok_11_220_a3 (by decide +kernel) (by rfl)
private theorem mean11_220_b4 : check data11 dataPacked11 220 (Count.b4 220) = true := numeric_to_check (Count.b4 220) Numeric.ok_11_220_b4 (by decide +kernel) (by rfl)
private theorem mean11_220_b3 : check data11 dataPacked11 220 (Count.b3 220) = true := numeric_to_check (Count.b3 220) Numeric.ok_11_220_b3 (by decide +kernel) (by rfl)

private theorem mean11_220 : core data11 dataPacked11 220 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_220_a4 ?_
  refine accept mean11_220_a3 ?_
  refine accept mean11_220_b4 ?_
  refine accept mean11_220_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_221_a4 : check data11 dataPacked11 221 (Count.a4 221) = true := numeric_to_check (Count.a4 221) Numeric.ok_11_221_a4 (by decide +kernel) (by rfl)
private theorem mean11_221_a3 : check data11 dataPacked11 221 (Count.a3 221) = true := numeric_to_check (Count.a3 221) Numeric.ok_11_221_a3 (by decide +kernel) (by rfl)
private theorem mean11_221_b4 : check data11 dataPacked11 221 (Count.b4 221) = true := numeric_to_check (Count.b4 221) Numeric.ok_11_221_b4 (by decide +kernel) (by rfl)
private theorem mean11_221_b3 : check data11 dataPacked11 221 (Count.b3 221) = true := numeric_to_check (Count.b3 221) Numeric.ok_11_221_b3 (by decide +kernel) (by rfl)

private theorem mean11_221 : core data11 dataPacked11 221 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_221_a4 ?_
  refine accept mean11_221_a3 ?_
  refine accept mean11_221_b4 ?_
  refine accept mean11_221_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_222_a4 : check data11 dataPacked11 222 (Count.a4 222) = true := numeric_to_check (Count.a4 222) Numeric.ok_11_222_a4 (by decide +kernel) (by rfl)
private theorem mean11_222_a3 : check data11 dataPacked11 222 (Count.a3 222) = true := numeric_to_check (Count.a3 222) Numeric.ok_11_222_a3 (by decide +kernel) (by rfl)
private theorem mean11_222_b4 : check data11 dataPacked11 222 (Count.b4 222) = true := numeric_to_check (Count.b4 222) Numeric.ok_11_222_b4 (by decide +kernel) (by rfl)
private theorem mean11_222_b3 : check data11 dataPacked11 222 (Count.b3 222) = true := numeric_to_check (Count.b3 222) Numeric.ok_11_222_b3 (by decide +kernel) (by rfl)

private theorem mean11_222 : core data11 dataPacked11 222 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_222_a4 ?_
  refine accept mean11_222_a3 ?_
  refine accept mean11_222_b4 ?_
  refine accept mean11_222_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_223_a4 : check data11 dataPacked11 223 (Count.a4 223) = true := numeric_to_check (Count.a4 223) Numeric.ok_11_223_a4 (by decide +kernel) (by rfl)
private theorem mean11_223_a3 : check data11 dataPacked11 223 (Count.a3 223) = true := numeric_to_check (Count.a3 223) Numeric.ok_11_223_a3 (by decide +kernel) (by rfl)
private theorem mean11_223_b4 : check data11 dataPacked11 223 (Count.b4 223) = true := numeric_to_check (Count.b4 223) Numeric.ok_11_223_b4 (by decide +kernel) (by rfl)
private theorem mean11_223_b3 : check data11 dataPacked11 223 (Count.b3 223) = true := numeric_to_check (Count.b3 223) Numeric.ok_11_223_b3 (by decide +kernel) (by rfl)

private theorem mean11_223 : core data11 dataPacked11 223 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_223_a4 ?_
  refine accept mean11_223_a3 ?_
  refine accept mean11_223_b4 ?_
  refine accept mean11_223_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE11V216 : Segment data11 dataPacked11 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean11_216)
  (single mean11_217))
  (join 218 1 1
  (single mean11_218)
  (single mean11_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean11_220)
  (single mean11_221))
  (join 222 1 1
  (single mean11_222)
  (single mean11_223))))


private theorem mean11_224_a4 : check data11 dataPacked11 224 (Count.a4 224) = true := numeric_to_check (Count.a4 224) Numeric.ok_11_224_a4 (by decide +kernel) (by rfl)
private theorem mean11_224_a3 : check data11 dataPacked11 224 (Count.a3 224) = true := numeric_to_check (Count.a3 224) Numeric.ok_11_224_a3 (by decide +kernel) (by rfl)
private theorem mean11_224_b4 : check data11 dataPacked11 224 (Count.b4 224) = true := numeric_to_check (Count.b4 224) Numeric.ok_11_224_b4 (by decide +kernel) (by rfl)
private theorem mean11_224_b3 : check data11 dataPacked11 224 (Count.b3 224) = true := numeric_to_check (Count.b3 224) Numeric.ok_11_224_b3 (by decide +kernel) (by rfl)

private theorem mean11_224 : core data11 dataPacked11 224 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_224_a4 ?_
  refine accept mean11_224_a3 ?_
  refine accept mean11_224_b4 ?_
  refine accept mean11_224_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_225_a4 : check data11 dataPacked11 225 (Count.a4 225) = true := numeric_to_check (Count.a4 225) Numeric.ok_11_225_a4 (by decide +kernel) (by rfl)
private theorem mean11_225_a3 : check data11 dataPacked11 225 (Count.a3 225) = true := numeric_to_check (Count.a3 225) Numeric.ok_11_225_a3 (by decide +kernel) (by rfl)
private theorem mean11_225_b4 : check data11 dataPacked11 225 (Count.b4 225) = true := numeric_to_check (Count.b4 225) Numeric.ok_11_225_b4 (by decide +kernel) (by rfl)
private theorem mean11_225_b3 : check data11 dataPacked11 225 (Count.b3 225) = true := numeric_to_check (Count.b3 225) Numeric.ok_11_225_b3 (by decide +kernel) (by rfl)

private theorem mean11_225 : core data11 dataPacked11 225 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_225_a4 ?_
  refine accept mean11_225_a3 ?_
  refine accept mean11_225_b4 ?_
  refine accept mean11_225_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_226_a4 : check data11 dataPacked11 226 (Count.a4 226) = true := numeric_to_check (Count.a4 226) Numeric.ok_11_226_a4 (by decide +kernel) (by rfl)
private theorem mean11_226_a3 : check data11 dataPacked11 226 (Count.a3 226) = true := numeric_to_check (Count.a3 226) Numeric.ok_11_226_a3 (by decide +kernel) (by rfl)
private theorem mean11_226_b4 : check data11 dataPacked11 226 (Count.b4 226) = true := numeric_to_check (Count.b4 226) Numeric.ok_11_226_b4 (by decide +kernel) (by rfl)
private theorem mean11_226_b3 : check data11 dataPacked11 226 (Count.b3 226) = true := numeric_to_check (Count.b3 226) Numeric.ok_11_226_b3 (by decide +kernel) (by rfl)

private theorem mean11_226 : core data11 dataPacked11 226 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_226_a4 ?_
  refine accept mean11_226_a3 ?_
  refine accept mean11_226_b4 ?_
  refine accept mean11_226_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_227_a4 : check data11 dataPacked11 227 (Count.a4 227) = true := numeric_to_check (Count.a4 227) Numeric.ok_11_227_a4 (by decide +kernel) (by rfl)
private theorem mean11_227_a3 : check data11 dataPacked11 227 (Count.a3 227) = true := numeric_to_check (Count.a3 227) Numeric.ok_11_227_a3 (by decide +kernel) (by rfl)
private theorem mean11_227_b4 : check data11 dataPacked11 227 (Count.b4 227) = true := numeric_to_check (Count.b4 227) Numeric.ok_11_227_b4 (by decide +kernel) (by rfl)
private theorem mean11_227_b3 : check data11 dataPacked11 227 (Count.b3 227) = true := numeric_to_check (Count.b3 227) Numeric.ok_11_227_b3 (by decide +kernel) (by rfl)

private theorem mean11_227 : core data11 dataPacked11 227 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_227_a4 ?_
  refine accept mean11_227_a3 ?_
  refine accept mean11_227_b4 ?_
  refine accept mean11_227_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_228_a4 : check data11 dataPacked11 228 (Count.a4 228) = true := numeric_to_check (Count.a4 228) Numeric.ok_11_228_a4 (by decide +kernel) (by rfl)
private theorem mean11_228_a3 : check data11 dataPacked11 228 (Count.a3 228) = true := numeric_to_check (Count.a3 228) Numeric.ok_11_228_a3 (by decide +kernel) (by rfl)
private theorem mean11_228_b4 : check data11 dataPacked11 228 (Count.b4 228) = true := numeric_to_check (Count.b4 228) Numeric.ok_11_228_b4 (by decide +kernel) (by rfl)
private theorem mean11_228_b3 : check data11 dataPacked11 228 (Count.b3 228) = true := numeric_to_check (Count.b3 228) Numeric.ok_11_228_b3 (by decide +kernel) (by rfl)

private theorem mean11_228 : core data11 dataPacked11 228 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_228_a4 ?_
  refine accept mean11_228_a3 ?_
  refine accept mean11_228_b4 ?_
  refine accept mean11_228_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_229_a4 : check data11 dataPacked11 229 (Count.a4 229) = true := numeric_to_check (Count.a4 229) Numeric.ok_11_229_a4 (by decide +kernel) (by rfl)
private theorem mean11_229_a3 : check data11 dataPacked11 229 (Count.a3 229) = true := numeric_to_check (Count.a3 229) Numeric.ok_11_229_a3 (by decide +kernel) (by rfl)
private theorem mean11_229_b4 : check data11 dataPacked11 229 (Count.b4 229) = true := numeric_to_check (Count.b4 229) Numeric.ok_11_229_b4 (by decide +kernel) (by rfl)
private theorem mean11_229_b3 : check data11 dataPacked11 229 (Count.b3 229) = true := numeric_to_check (Count.b3 229) Numeric.ok_11_229_b3 (by decide +kernel) (by rfl)

private theorem mean11_229 : core data11 dataPacked11 229 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_229_a4 ?_
  refine accept mean11_229_a3 ?_
  refine accept mean11_229_b4 ?_
  refine accept mean11_229_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_230_a4 : check data11 dataPacked11 230 (Count.a4 230) = true := numeric_to_check (Count.a4 230) Numeric.ok_11_230_a4 (by decide +kernel) (by rfl)
private theorem mean11_230_a3 : check data11 dataPacked11 230 (Count.a3 230) = true := numeric_to_check (Count.a3 230) Numeric.ok_11_230_a3 (by decide +kernel) (by rfl)
private theorem mean11_230_b4 : check data11 dataPacked11 230 (Count.b4 230) = true := numeric_to_check (Count.b4 230) Numeric.ok_11_230_b4 (by decide +kernel) (by rfl)
private theorem mean11_230_b3 : check data11 dataPacked11 230 (Count.b3 230) = true := numeric_to_check (Count.b3 230) Numeric.ok_11_230_b3 (by decide +kernel) (by rfl)

private theorem mean11_230 : core data11 dataPacked11 230 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_230_a4 ?_
  refine accept mean11_230_a3 ?_
  refine accept mean11_230_b4 ?_
  refine accept mean11_230_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_231_a4 : check data11 dataPacked11 231 (Count.a4 231) = true := numeric_to_check (Count.a4 231) Numeric.ok_11_231_a4 (by decide +kernel) (by rfl)
private theorem mean11_231_a3 : check data11 dataPacked11 231 (Count.a3 231) = true := numeric_to_check (Count.a3 231) Numeric.ok_11_231_a3 (by decide +kernel) (by rfl)
private theorem mean11_231_b4 : check data11 dataPacked11 231 (Count.b4 231) = true := numeric_to_check (Count.b4 231) Numeric.ok_11_231_b4 (by decide +kernel) (by rfl)
private theorem mean11_231_b3 : check data11 dataPacked11 231 (Count.b3 231) = true := numeric_to_check (Count.b3 231) Numeric.ok_11_231_b3 (by decide +kernel) (by rfl)

private theorem mean11_231 : core data11 dataPacked11 231 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_231_a4 ?_
  refine accept mean11_231_a3 ?_
  refine accept mean11_231_b4 ?_
  refine accept mean11_231_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE11V224 : Segment data11 dataPacked11 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean11_224)
  (single mean11_225))
  (join 226 1 1
  (single mean11_226)
  (single mean11_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean11_228)
  (single mean11_229))
  (join 230 1 1
  (single mean11_230)
  (single mean11_231))))


private theorem mean11_232_a4 : check data11 dataPacked11 232 (Count.a4 232) = true := numeric_to_check (Count.a4 232) Numeric.ok_11_232_a4 (by decide +kernel) (by rfl)
private theorem mean11_232_a3 : check data11 dataPacked11 232 (Count.a3 232) = true := numeric_to_check (Count.a3 232) Numeric.ok_11_232_a3 (by decide +kernel) (by rfl)
private theorem mean11_232_b4 : check data11 dataPacked11 232 (Count.b4 232) = true := numeric_to_check (Count.b4 232) Numeric.ok_11_232_b4 (by decide +kernel) (by rfl)
private theorem mean11_232_b3 : check data11 dataPacked11 232 (Count.b3 232) = true := numeric_to_check (Count.b3 232) Numeric.ok_11_232_b3 (by decide +kernel) (by rfl)

private theorem mean11_232 : core data11 dataPacked11 232 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_232_a4 ?_
  refine accept mean11_232_a3 ?_
  refine accept mean11_232_b4 ?_
  refine accept mean11_232_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_233_a4 : check data11 dataPacked11 233 (Count.a4 233) = true := numeric_to_check (Count.a4 233) Numeric.ok_11_233_a4 (by decide +kernel) (by rfl)
private theorem mean11_233_a3 : check data11 dataPacked11 233 (Count.a3 233) = true := numeric_to_check (Count.a3 233) Numeric.ok_11_233_a3 (by decide +kernel) (by rfl)
private theorem mean11_233_b4 : check data11 dataPacked11 233 (Count.b4 233) = true := numeric_to_check (Count.b4 233) Numeric.ok_11_233_b4 (by decide +kernel) (by rfl)
private theorem mean11_233_b3 : check data11 dataPacked11 233 (Count.b3 233) = true := numeric_to_check (Count.b3 233) Numeric.ok_11_233_b3 (by decide +kernel) (by rfl)

private theorem mean11_233 : core data11 dataPacked11 233 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_233_a4 ?_
  refine accept mean11_233_a3 ?_
  refine accept mean11_233_b4 ?_
  refine accept mean11_233_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_234_a4 : check data11 dataPacked11 234 (Count.a4 234) = true := numeric_to_check (Count.a4 234) Numeric.ok_11_234_a4 (by decide +kernel) (by rfl)
private theorem mean11_234_a3 : check data11 dataPacked11 234 (Count.a3 234) = true := numeric_to_check (Count.a3 234) Numeric.ok_11_234_a3 (by decide +kernel) (by rfl)
private theorem mean11_234_b4 : check data11 dataPacked11 234 (Count.b4 234) = true := numeric_to_check (Count.b4 234) Numeric.ok_11_234_b4 (by decide +kernel) (by rfl)
private theorem mean11_234_b3 : check data11 dataPacked11 234 (Count.b3 234) = true := numeric_to_check (Count.b3 234) Numeric.ok_11_234_b3 (by decide +kernel) (by rfl)

private theorem mean11_234 : core data11 dataPacked11 234 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_234_a4 ?_
  refine accept mean11_234_a3 ?_
  refine accept mean11_234_b4 ?_
  refine accept mean11_234_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_235_a4 : check data11 dataPacked11 235 (Count.a4 235) = true := numeric_to_check (Count.a4 235) Numeric.ok_11_235_a4 (by decide +kernel) (by rfl)
private theorem mean11_235_a3 : check data11 dataPacked11 235 (Count.a3 235) = true := numeric_to_check (Count.a3 235) Numeric.ok_11_235_a3 (by decide +kernel) (by rfl)
private theorem mean11_235_b4 : check data11 dataPacked11 235 (Count.b4 235) = true := numeric_to_check (Count.b4 235) Numeric.ok_11_235_b4 (by decide +kernel) (by rfl)
private theorem mean11_235_b3 : check data11 dataPacked11 235 (Count.b3 235) = true := numeric_to_check (Count.b3 235) Numeric.ok_11_235_b3 (by decide +kernel) (by rfl)

private theorem mean11_235 : core data11 dataPacked11 235 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_235_a4 ?_
  refine accept mean11_235_a3 ?_
  refine accept mean11_235_b4 ?_
  refine accept mean11_235_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_236_a4 : check data11 dataPacked11 236 (Count.a4 236) = true := numeric_to_check (Count.a4 236) Numeric.ok_11_236_a4 (by decide +kernel) (by rfl)
private theorem mean11_236_a3 : check data11 dataPacked11 236 (Count.a3 236) = true := numeric_to_check (Count.a3 236) Numeric.ok_11_236_a3 (by decide +kernel) (by rfl)
private theorem mean11_236_b4 : check data11 dataPacked11 236 (Count.b4 236) = true := numeric_to_check (Count.b4 236) Numeric.ok_11_236_b4 (by decide +kernel) (by rfl)
private theorem mean11_236_b3 : check data11 dataPacked11 236 (Count.b3 236) = true := numeric_to_check (Count.b3 236) Numeric.ok_11_236_b3 (by decide +kernel) (by rfl)

private theorem mean11_236 : core data11 dataPacked11 236 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_236_a4 ?_
  refine accept mean11_236_a3 ?_
  refine accept mean11_236_b4 ?_
  refine accept mean11_236_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_237_a4 : check data11 dataPacked11 237 (Count.a4 237) = true := numeric_to_check (Count.a4 237) Numeric.ok_11_237_a4 (by decide +kernel) (by rfl)
private theorem mean11_237_a3 : check data11 dataPacked11 237 (Count.a3 237) = true := numeric_to_check (Count.a3 237) Numeric.ok_11_237_a3 (by decide +kernel) (by rfl)
private theorem mean11_237_b4 : check data11 dataPacked11 237 (Count.b4 237) = true := numeric_to_check (Count.b4 237) Numeric.ok_11_237_b4 (by decide +kernel) (by rfl)
private theorem mean11_237_b3 : check data11 dataPacked11 237 (Count.b3 237) = true := numeric_to_check (Count.b3 237) Numeric.ok_11_237_b3 (by decide +kernel) (by rfl)

private theorem mean11_237 : core data11 dataPacked11 237 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_237_a4 ?_
  refine accept mean11_237_a3 ?_
  refine accept mean11_237_b4 ?_
  refine accept mean11_237_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_238_a4 : check data11 dataPacked11 238 (Count.a4 238) = true := numeric_to_check (Count.a4 238) Numeric.ok_11_238_a4 (by decide +kernel) (by rfl)
private theorem mean11_238_a3 : check data11 dataPacked11 238 (Count.a3 238) = true := numeric_to_check (Count.a3 238) Numeric.ok_11_238_a3 (by decide +kernel) (by rfl)
private theorem mean11_238_b4 : check data11 dataPacked11 238 (Count.b4 238) = true := numeric_to_check (Count.b4 238) Numeric.ok_11_238_b4 (by decide +kernel) (by rfl)
private theorem mean11_238_b3 : check data11 dataPacked11 238 (Count.b3 238) = true := numeric_to_check (Count.b3 238) Numeric.ok_11_238_b3 (by decide +kernel) (by rfl)

private theorem mean11_238 : core data11 dataPacked11 238 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_238_a4 ?_
  refine accept mean11_238_a3 ?_
  refine accept mean11_238_b4 ?_
  refine accept mean11_238_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_239_a4 : check data11 dataPacked11 239 (Count.a4 239) = true := numeric_to_check (Count.a4 239) Numeric.ok_11_239_a4 (by decide +kernel) (by rfl)
private theorem mean11_239_a3 : check data11 dataPacked11 239 (Count.a3 239) = true := numeric_to_check (Count.a3 239) Numeric.ok_11_239_a3 (by decide +kernel) (by rfl)
private theorem mean11_239_b4 : check data11 dataPacked11 239 (Count.b4 239) = true := numeric_to_check (Count.b4 239) Numeric.ok_11_239_b4 (by decide +kernel) (by rfl)
private theorem mean11_239_b3 : check data11 dataPacked11 239 (Count.b3 239) = true := numeric_to_check (Count.b3 239) Numeric.ok_11_239_b3 (by decide +kernel) (by rfl)

private theorem mean11_239 : core data11 dataPacked11 239 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_239_a4 ?_
  refine accept mean11_239_a3 ?_
  refine accept mean11_239_b4 ?_
  refine accept mean11_239_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE11V232 : Segment data11 dataPacked11 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean11_232)
  (single mean11_233))
  (join 234 1 1
  (single mean11_234)
  (single mean11_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean11_236)
  (single mean11_237))
  (join 238 1 1
  (single mean11_238)
  (single mean11_239))))


private theorem mean11_240_a4 : check data11 dataPacked11 240 (Count.a4 240) = true := numeric_to_check (Count.a4 240) Numeric.ok_11_240_a4 (by decide +kernel) (by rfl)
private theorem mean11_240_a3 : check data11 dataPacked11 240 (Count.a3 240) = true := numeric_to_check (Count.a3 240) Numeric.ok_11_240_a3 (by decide +kernel) (by rfl)
private theorem mean11_240_b4 : check data11 dataPacked11 240 (Count.b4 240) = true := numeric_to_check (Count.b4 240) Numeric.ok_11_240_b4 (by decide +kernel) (by rfl)
private theorem mean11_240_b3 : check data11 dataPacked11 240 (Count.b3 240) = true := numeric_to_check (Count.b3 240) Numeric.ok_11_240_b3 (by decide +kernel) (by rfl)

private theorem mean11_240 : core data11 dataPacked11 240 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_240_a4 ?_
  refine accept mean11_240_a3 ?_
  refine accept mean11_240_b4 ?_
  refine accept mean11_240_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_241_a4 : check data11 dataPacked11 241 (Count.a4 241) = true := numeric_to_check (Count.a4 241) Numeric.ok_11_241_a4 (by decide +kernel) (by rfl)
private theorem mean11_241_a3 : check data11 dataPacked11 241 (Count.a3 241) = true := numeric_to_check (Count.a3 241) Numeric.ok_11_241_a3 (by decide +kernel) (by rfl)
private theorem mean11_241_b4 : check data11 dataPacked11 241 (Count.b4 241) = true := numeric_to_check (Count.b4 241) Numeric.ok_11_241_b4 (by decide +kernel) (by rfl)
private theorem mean11_241_b3 : check data11 dataPacked11 241 (Count.b3 241) = true := numeric_to_check (Count.b3 241) Numeric.ok_11_241_b3 (by decide +kernel) (by rfl)

private theorem mean11_241 : core data11 dataPacked11 241 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_241_a4 ?_
  refine accept mean11_241_a3 ?_
  refine accept mean11_241_b4 ?_
  refine accept mean11_241_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_242_a4 : check data11 dataPacked11 242 (Count.a4 242) = true := numeric_to_check (Count.a4 242) Numeric.ok_11_242_a4 (by decide +kernel) (by rfl)
private theorem mean11_242_a3 : check data11 dataPacked11 242 (Count.a3 242) = true := numeric_to_check (Count.a3 242) Numeric.ok_11_242_a3 (by decide +kernel) (by rfl)
private theorem mean11_242_b4 : check data11 dataPacked11 242 (Count.b4 242) = true := numeric_to_check (Count.b4 242) Numeric.ok_11_242_b4 (by decide +kernel) (by rfl)
private theorem mean11_242_b3 : check data11 dataPacked11 242 (Count.b3 242) = true := numeric_to_check (Count.b3 242) Numeric.ok_11_242_b3 (by decide +kernel) (by rfl)

private theorem mean11_242 : core data11 dataPacked11 242 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_242_a4 ?_
  refine accept mean11_242_a3 ?_
  refine accept mean11_242_b4 ?_
  refine accept mean11_242_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_243_a4 : check data11 dataPacked11 243 (Count.a4 243) = true := numeric_to_check (Count.a4 243) Numeric.ok_11_243_a4 (by decide +kernel) (by rfl)
private theorem mean11_243_a3 : check data11 dataPacked11 243 (Count.a3 243) = true := numeric_to_check (Count.a3 243) Numeric.ok_11_243_a3 (by decide +kernel) (by rfl)
private theorem mean11_243_b4 : check data11 dataPacked11 243 (Count.b4 243) = true := numeric_to_check (Count.b4 243) Numeric.ok_11_243_b4 (by decide +kernel) (by rfl)
private theorem mean11_243_b3 : check data11 dataPacked11 243 (Count.b3 243) = true := numeric_to_check (Count.b3 243) Numeric.ok_11_243_b3 (by decide +kernel) (by rfl)

private theorem mean11_243 : core data11 dataPacked11 243 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_243_a4 ?_
  refine accept mean11_243_a3 ?_
  refine accept mean11_243_b4 ?_
  refine accept mean11_243_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_244_a4 : check data11 dataPacked11 244 (Count.a4 244) = true := numeric_to_check (Count.a4 244) Numeric.ok_11_244_a4 (by decide +kernel) (by rfl)
private theorem mean11_244_a3 : check data11 dataPacked11 244 (Count.a3 244) = true := numeric_to_check (Count.a3 244) Numeric.ok_11_244_a3 (by decide +kernel) (by rfl)
private theorem mean11_244_b4 : check data11 dataPacked11 244 (Count.b4 244) = true := numeric_to_check (Count.b4 244) Numeric.ok_11_244_b4 (by decide +kernel) (by rfl)
private theorem mean11_244_b3 : check data11 dataPacked11 244 (Count.b3 244) = true := numeric_to_check (Count.b3 244) Numeric.ok_11_244_b3 (by decide +kernel) (by rfl)

private theorem mean11_244 : core data11 dataPacked11 244 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_244_a4 ?_
  refine accept mean11_244_a3 ?_
  refine accept mean11_244_b4 ?_
  refine accept mean11_244_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_245_a4 : check data11 dataPacked11 245 (Count.a4 245) = true := numeric_to_check (Count.a4 245) Numeric.ok_11_245_a4 (by decide +kernel) (by rfl)
private theorem mean11_245_a3 : check data11 dataPacked11 245 (Count.a3 245) = true := numeric_to_check (Count.a3 245) Numeric.ok_11_245_a3 (by decide +kernel) (by rfl)
private theorem mean11_245_b4 : check data11 dataPacked11 245 (Count.b4 245) = true := numeric_to_check (Count.b4 245) Numeric.ok_11_245_b4 (by decide +kernel) (by rfl)
private theorem mean11_245_b3 : check data11 dataPacked11 245 (Count.b3 245) = true := numeric_to_check (Count.b3 245) Numeric.ok_11_245_b3 (by decide +kernel) (by rfl)

private theorem mean11_245 : core data11 dataPacked11 245 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_245_a4 ?_
  refine accept mean11_245_a3 ?_
  refine accept mean11_245_b4 ?_
  refine accept mean11_245_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_246_a4 : check data11 dataPacked11 246 (Count.a4 246) = true := numeric_to_check (Count.a4 246) Numeric.ok_11_246_a4 (by decide +kernel) (by rfl)
private theorem mean11_246_a3 : check data11 dataPacked11 246 (Count.a3 246) = true := numeric_to_check (Count.a3 246) Numeric.ok_11_246_a3 (by decide +kernel) (by rfl)
private theorem mean11_246_b4 : check data11 dataPacked11 246 (Count.b4 246) = true := numeric_to_check (Count.b4 246) Numeric.ok_11_246_b4 (by decide +kernel) (by rfl)
private theorem mean11_246_b3 : check data11 dataPacked11 246 (Count.b3 246) = true := numeric_to_check (Count.b3 246) Numeric.ok_11_246_b3 (by decide +kernel) (by rfl)

private theorem mean11_246 : core data11 dataPacked11 246 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_246_a4 ?_
  refine accept mean11_246_a3 ?_
  refine accept mean11_246_b4 ?_
  refine accept mean11_246_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_247_a4 : check data11 dataPacked11 247 (Count.a4 247) = true := numeric_to_check (Count.a4 247) Numeric.ok_11_247_a4 (by decide +kernel) (by rfl)
private theorem mean11_247_a3 : check data11 dataPacked11 247 (Count.a3 247) = true := numeric_to_check (Count.a3 247) Numeric.ok_11_247_a3 (by decide +kernel) (by rfl)
private theorem mean11_247_b4 : check data11 dataPacked11 247 (Count.b4 247) = true := numeric_to_check (Count.b4 247) Numeric.ok_11_247_b4 (by decide +kernel) (by rfl)
private theorem mean11_247_b3 : check data11 dataPacked11 247 (Count.b3 247) = true := numeric_to_check (Count.b3 247) Numeric.ok_11_247_b3 (by decide +kernel) (by rfl)

private theorem mean11_247 : core data11 dataPacked11 247 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_247_a4 ?_
  refine accept mean11_247_a3 ?_
  refine accept mean11_247_b4 ?_
  refine accept mean11_247_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE11V240 : Segment data11 dataPacked11 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean11_240)
  (single mean11_241))
  (join 242 1 1
  (single mean11_242)
  (single mean11_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean11_244)
  (single mean11_245))
  (join 246 1 1
  (single mean11_246)
  (single mean11_247))))


private theorem mean11_248_a4 : check data11 dataPacked11 248 (Count.a4 248) = true := numeric_to_check (Count.a4 248) Numeric.ok_11_248_a4 (by decide +kernel) (by rfl)
private theorem mean11_248_a3 : check data11 dataPacked11 248 (Count.a3 248) = true := numeric_to_check (Count.a3 248) Numeric.ok_11_248_a3 (by decide +kernel) (by rfl)
private theorem mean11_248_b4 : check data11 dataPacked11 248 (Count.b4 248) = true := numeric_to_check (Count.b4 248) Numeric.ok_11_248_b4 (by decide +kernel) (by rfl)
private theorem mean11_248_b3 : check data11 dataPacked11 248 (Count.b3 248) = true := numeric_to_check (Count.b3 248) Numeric.ok_11_248_b3 (by decide +kernel) (by rfl)

private theorem mean11_248 : core data11 dataPacked11 248 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_248_a4 ?_
  refine accept mean11_248_a3 ?_
  refine accept mean11_248_b4 ?_
  refine accept mean11_248_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_249_a4 : check data11 dataPacked11 249 (Count.a4 249) = true := numeric_to_check (Count.a4 249) Numeric.ok_11_249_a4 (by decide +kernel) (by rfl)
private theorem mean11_249_a3 : check data11 dataPacked11 249 (Count.a3 249) = true := numeric_to_check (Count.a3 249) Numeric.ok_11_249_a3 (by decide +kernel) (by rfl)
private theorem mean11_249_b4 : check data11 dataPacked11 249 (Count.b4 249) = true := numeric_to_check (Count.b4 249) Numeric.ok_11_249_b4 (by decide +kernel) (by rfl)
private theorem mean11_249_b3 : check data11 dataPacked11 249 (Count.b3 249) = true := numeric_to_check (Count.b3 249) Numeric.ok_11_249_b3 (by decide +kernel) (by rfl)

private theorem mean11_249 : core data11 dataPacked11 249 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_249_a4 ?_
  refine accept mean11_249_a3 ?_
  refine accept mean11_249_b4 ?_
  refine accept mean11_249_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_250_a4 : check data11 dataPacked11 250 (Count.a4 250) = true := numeric_to_check (Count.a4 250) Numeric.ok_11_250_a4 (by decide +kernel) (by rfl)
private theorem mean11_250_a3 : check data11 dataPacked11 250 (Count.a3 250) = true := numeric_to_check (Count.a3 250) Numeric.ok_11_250_a3 (by decide +kernel) (by rfl)
private theorem mean11_250_b4 : check data11 dataPacked11 250 (Count.b4 250) = true := numeric_to_check (Count.b4 250) Numeric.ok_11_250_b4 (by decide +kernel) (by rfl)
private theorem mean11_250_b3 : check data11 dataPacked11 250 (Count.b3 250) = true := numeric_to_check (Count.b3 250) Numeric.ok_11_250_b3 (by decide +kernel) (by rfl)

private theorem mean11_250 : core data11 dataPacked11 250 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_250_a4 ?_
  refine accept mean11_250_a3 ?_
  refine accept mean11_250_b4 ?_
  refine accept mean11_250_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_251_a4 : check data11 dataPacked11 251 (Count.a4 251) = true := numeric_to_check (Count.a4 251) Numeric.ok_11_251_a4 (by decide +kernel) (by rfl)
private theorem mean11_251_a3 : check data11 dataPacked11 251 (Count.a3 251) = true := numeric_to_check (Count.a3 251) Numeric.ok_11_251_a3 (by decide +kernel) (by rfl)
private theorem mean11_251_b4 : check data11 dataPacked11 251 (Count.b4 251) = true := numeric_to_check (Count.b4 251) Numeric.ok_11_251_b4 (by decide +kernel) (by rfl)
private theorem mean11_251_b3 : check data11 dataPacked11 251 (Count.b3 251) = true := numeric_to_check (Count.b3 251) Numeric.ok_11_251_b3 (by decide +kernel) (by rfl)

private theorem mean11_251 : core data11 dataPacked11 251 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_251_a4 ?_
  refine accept mean11_251_a3 ?_
  refine accept mean11_251_b4 ?_
  refine accept mean11_251_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_252_a4 : check data11 dataPacked11 252 (Count.a4 252) = true := numeric_to_check (Count.a4 252) Numeric.ok_11_252_a4 (by decide +kernel) (by rfl)
private theorem mean11_252_a3 : check data11 dataPacked11 252 (Count.a3 252) = true := numeric_to_check (Count.a3 252) Numeric.ok_11_252_a3 (by decide +kernel) (by rfl)
private theorem mean11_252_b4 : check data11 dataPacked11 252 (Count.b4 252) = true := numeric_to_check (Count.b4 252) Numeric.ok_11_252_b4 (by decide +kernel) (by rfl)
private theorem mean11_252_b3 : check data11 dataPacked11 252 (Count.b3 252) = true := numeric_to_check (Count.b3 252) Numeric.ok_11_252_b3 (by decide +kernel) (by rfl)

private theorem mean11_252 : core data11 dataPacked11 252 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_252_a4 ?_
  refine accept mean11_252_a3 ?_
  refine accept mean11_252_b4 ?_
  refine accept mean11_252_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_253_a4 : check data11 dataPacked11 253 (Count.a4 253) = true := numeric_to_check (Count.a4 253) Numeric.ok_11_253_a4 (by decide +kernel) (by rfl)
private theorem mean11_253_a3 : check data11 dataPacked11 253 (Count.a3 253) = true := numeric_to_check (Count.a3 253) Numeric.ok_11_253_a3 (by decide +kernel) (by rfl)
private theorem mean11_253_b4 : check data11 dataPacked11 253 (Count.b4 253) = true := numeric_to_check (Count.b4 253) Numeric.ok_11_253_b4 (by decide +kernel) (by rfl)
private theorem mean11_253_b3 : check data11 dataPacked11 253 (Count.b3 253) = true := numeric_to_check (Count.b3 253) Numeric.ok_11_253_b3 (by decide +kernel) (by rfl)

private theorem mean11_253 : core data11 dataPacked11 253 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_253_a4 ?_
  refine accept mean11_253_a3 ?_
  refine accept mean11_253_b4 ?_
  refine accept mean11_253_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_254_a4 : check data11 dataPacked11 254 (Count.a4 254) = true := numeric_to_check (Count.a4 254) Numeric.ok_11_254_a4 (by decide +kernel) (by rfl)
private theorem mean11_254_a3 : check data11 dataPacked11 254 (Count.a3 254) = true := numeric_to_check (Count.a3 254) Numeric.ok_11_254_a3 (by decide +kernel) (by rfl)
private theorem mean11_254_b4 : check data11 dataPacked11 254 (Count.b4 254) = true := numeric_to_check (Count.b4 254) Numeric.ok_11_254_b4 (by decide +kernel) (by rfl)
private theorem mean11_254_b3 : check data11 dataPacked11 254 (Count.b3 254) = true := numeric_to_check (Count.b3 254) Numeric.ok_11_254_b3 (by decide +kernel) (by rfl)

private theorem mean11_254 : core data11 dataPacked11 254 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_254_a4 ?_
  refine accept mean11_254_a3 ?_
  refine accept mean11_254_b4 ?_
  refine accept mean11_254_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_255_a4 : check data11 dataPacked11 255 (Count.a4 255) = true := numeric_to_check (Count.a4 255) Numeric.ok_11_255_a4 (by decide +kernel) (by rfl)
private theorem mean11_255_a3 : check data11 dataPacked11 255 (Count.a3 255) = true := numeric_to_check (Count.a3 255) Numeric.ok_11_255_a3 (by decide +kernel) (by rfl)
private theorem mean11_255_b4 : check data11 dataPacked11 255 (Count.b4 255) = true := numeric_to_check (Count.b4 255) Numeric.ok_11_255_b4 (by decide +kernel) (by rfl)
private theorem mean11_255_b3 : check data11 dataPacked11 255 (Count.b3 255) = true := numeric_to_check (Count.b3 255) Numeric.ok_11_255_b3 (by decide +kernel) (by rfl)

private theorem mean11_255 : core data11 dataPacked11 255 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_255_a4 ?_
  refine accept mean11_255_a3 ?_
  refine accept mean11_255_b4 ?_
  refine accept mean11_255_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE11V248 : Segment data11 dataPacked11 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean11_248)
  (single mean11_249))
  (join 250 1 1
  (single mean11_250)
  (single mean11_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean11_252)
  (single mean11_253))
  (join 254 1 1
  (single mean11_254)
  (single mean11_255))))


private theorem mean11_256_a4 : check data11 dataPacked11 256 (Count.a4 256) = true := numeric_to_check (Count.a4 256) Numeric.ok_11_256_a4 (by decide +kernel) (by rfl)
private theorem mean11_256_a3 : check data11 dataPacked11 256 (Count.a3 256) = true := numeric_to_check (Count.a3 256) Numeric.ok_11_256_a3 (by decide +kernel) (by rfl)
private theorem mean11_256_b4 : check data11 dataPacked11 256 (Count.b4 256) = true := numeric_to_check (Count.b4 256) Numeric.ok_11_256_b4 (by decide +kernel) (by rfl)
private theorem mean11_256_b3 : check data11 dataPacked11 256 (Count.b3 256) = true := numeric_to_check (Count.b3 256) Numeric.ok_11_256_b3 (by decide +kernel) (by rfl)

private theorem mean11_256 : core data11 dataPacked11 256 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_256_a4 ?_
  refine accept mean11_256_a3 ?_
  refine accept mean11_256_b4 ?_
  refine accept mean11_256_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_257_a4 : check data11 dataPacked11 257 (Count.a4 257) = true := numeric_to_check (Count.a4 257) Numeric.ok_11_257_a4 (by decide +kernel) (by rfl)
private theorem mean11_257_a3 : check data11 dataPacked11 257 (Count.a3 257) = true := numeric_to_check (Count.a3 257) Numeric.ok_11_257_a3 (by decide +kernel) (by rfl)
private theorem mean11_257_b4 : check data11 dataPacked11 257 (Count.b4 257) = true := numeric_to_check (Count.b4 257) Numeric.ok_11_257_b4 (by decide +kernel) (by rfl)
private theorem mean11_257_b3 : check data11 dataPacked11 257 (Count.b3 257) = true := numeric_to_check (Count.b3 257) Numeric.ok_11_257_b3 (by decide +kernel) (by rfl)

private theorem mean11_257 : core data11 dataPacked11 257 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_257_a4 ?_
  refine accept mean11_257_a3 ?_
  refine accept mean11_257_b4 ?_
  refine accept mean11_257_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_258_a4 : check data11 dataPacked11 258 (Count.a4 258) = true := numeric_to_check (Count.a4 258) Numeric.ok_11_258_a4 (by decide +kernel) (by rfl)
private theorem mean11_258_a3 : check data11 dataPacked11 258 (Count.a3 258) = true := numeric_to_check (Count.a3 258) Numeric.ok_11_258_a3 (by decide +kernel) (by rfl)
private theorem mean11_258_b4 : check data11 dataPacked11 258 (Count.b4 258) = true := numeric_to_check (Count.b4 258) Numeric.ok_11_258_b4 (by decide +kernel) (by rfl)
private theorem mean11_258_b3 : check data11 dataPacked11 258 (Count.b3 258) = true := numeric_to_check (Count.b3 258) Numeric.ok_11_258_b3 (by decide +kernel) (by rfl)

private theorem mean11_258 : core data11 dataPacked11 258 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_258_a4 ?_
  refine accept mean11_258_a3 ?_
  refine accept mean11_258_b4 ?_
  refine accept mean11_258_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_259_a4 : check data11 dataPacked11 259 (Count.a4 259) = true := numeric_to_check (Count.a4 259) Numeric.ok_11_259_a4 (by decide +kernel) (by rfl)
private theorem mean11_259_a3 : check data11 dataPacked11 259 (Count.a3 259) = true := numeric_to_check (Count.a3 259) Numeric.ok_11_259_a3 (by decide +kernel) (by rfl)
private theorem mean11_259_b4 : check data11 dataPacked11 259 (Count.b4 259) = true := numeric_to_check (Count.b4 259) Numeric.ok_11_259_b4 (by decide +kernel) (by rfl)
private theorem mean11_259_b3 : check data11 dataPacked11 259 (Count.b3 259) = true := numeric_to_check (Count.b3 259) Numeric.ok_11_259_b3 (by decide +kernel) (by rfl)

private theorem mean11_259 : core data11 dataPacked11 259 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_259_a4 ?_
  refine accept mean11_259_a3 ?_
  refine accept mean11_259_b4 ?_
  refine accept mean11_259_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_260_a4 : check data11 dataPacked11 260 (Count.a4 260) = true := numeric_to_check (Count.a4 260) Numeric.ok_11_260_a4 (by decide +kernel) (by rfl)
private theorem mean11_260_a3 : check data11 dataPacked11 260 (Count.a3 260) = true := numeric_to_check (Count.a3 260) Numeric.ok_11_260_a3 (by decide +kernel) (by rfl)
private theorem mean11_260_b4 : check data11 dataPacked11 260 (Count.b4 260) = true := numeric_to_check (Count.b4 260) Numeric.ok_11_260_b4 (by decide +kernel) (by rfl)
private theorem mean11_260_b3 : check data11 dataPacked11 260 (Count.b3 260) = true := numeric_to_check (Count.b3 260) Numeric.ok_11_260_b3 (by decide +kernel) (by rfl)

private theorem mean11_260 : core data11 dataPacked11 260 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_260_a4 ?_
  refine accept mean11_260_a3 ?_
  refine accept mean11_260_b4 ?_
  refine accept mean11_260_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_261_a4 : check data11 dataPacked11 261 (Count.a4 261) = true := numeric_to_check (Count.a4 261) Numeric.ok_11_261_a4 (by decide +kernel) (by rfl)
private theorem mean11_261_a3 : check data11 dataPacked11 261 (Count.a3 261) = true := numeric_to_check (Count.a3 261) Numeric.ok_11_261_a3 (by decide +kernel) (by rfl)
private theorem mean11_261_b4 : check data11 dataPacked11 261 (Count.b4 261) = true := numeric_to_check (Count.b4 261) Numeric.ok_11_261_b4 (by decide +kernel) (by rfl)
private theorem mean11_261_b3 : check data11 dataPacked11 261 (Count.b3 261) = true := numeric_to_check (Count.b3 261) Numeric.ok_11_261_b3 (by decide +kernel) (by rfl)

private theorem mean11_261 : core data11 dataPacked11 261 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_261_a4 ?_
  refine accept mean11_261_a3 ?_
  refine accept mean11_261_b4 ?_
  refine accept mean11_261_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_262_a4 : check data11 dataPacked11 262 (Count.a4 262) = true := numeric_to_check (Count.a4 262) Numeric.ok_11_262_a4 (by decide +kernel) (by rfl)
private theorem mean11_262_a3 : check data11 dataPacked11 262 (Count.a3 262) = true := numeric_to_check (Count.a3 262) Numeric.ok_11_262_a3 (by decide +kernel) (by rfl)
private theorem mean11_262_b4 : check data11 dataPacked11 262 (Count.b4 262) = true := numeric_to_check (Count.b4 262) Numeric.ok_11_262_b4 (by decide +kernel) (by rfl)
private theorem mean11_262_b3 : check data11 dataPacked11 262 (Count.b3 262) = true := numeric_to_check (Count.b3 262) Numeric.ok_11_262_b3 (by decide +kernel) (by rfl)

private theorem mean11_262 : core data11 dataPacked11 262 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_262_a4 ?_
  refine accept mean11_262_a3 ?_
  refine accept mean11_262_b4 ?_
  refine accept mean11_262_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean11_263_a4 : check data11 dataPacked11 263 (Count.a4 263) = true := numeric_to_check (Count.a4 263) Numeric.ok_11_263_a4 (by decide +kernel) (by rfl)
private theorem mean11_263_a3 : check data11 dataPacked11 263 (Count.a3 263) = true := numeric_to_check (Count.a3 263) Numeric.ok_11_263_a3 (by decide +kernel) (by rfl)
private theorem mean11_263_b4 : check data11 dataPacked11 263 (Count.b4 263) = true := numeric_to_check (Count.b4 263) Numeric.ok_11_263_b4 (by decide +kernel) (by rfl)
private theorem mean11_263_b3 : check data11 dataPacked11 263 (Count.b3 263) = true := numeric_to_check (Count.b3 263) Numeric.ok_11_263_b3 (by decide +kernel) (by rfl)

private theorem mean11_263 : core data11 dataPacked11 263 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_263_a4 ?_
  refine accept mean11_263_a3 ?_
  refine accept mean11_263_b4 ?_
  refine accept mean11_263_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE11V256 : Segment data11 dataPacked11 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean11_256)
  (single mean11_257))
  (join 258 1 1
  (single mean11_258)
  (single mean11_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean11_260)
  (single mean11_261))
  (join 262 1 1
  (single mean11_262)
  (single mean11_263))))

end Reservations.Exterior.CertKernel.Ultra
