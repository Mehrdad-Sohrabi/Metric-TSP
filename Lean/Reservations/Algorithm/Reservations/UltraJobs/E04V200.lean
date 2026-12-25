import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData04

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean04_200_a4 : check data04 dataPacked04 200 (Count.a4 200) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_200_a3 : check data04 dataPacked04 200 (Count.a3 200) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_200_b4 : check data04 dataPacked04 200 (Count.b4 200) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_200_b3 : check data04 dataPacked04 200 (Count.b3 200) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_200 : core data04 dataPacked04 200 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_200_a4 ?_
  refine accept mean04_200_a3 ?_
  refine accept mean04_200_b4 ?_
  refine accept mean04_200_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_201_a4 : check data04 dataPacked04 201 (Count.a4 201) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_201_a3 : check data04 dataPacked04 201 (Count.a3 201) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_201_b4 : check data04 dataPacked04 201 (Count.b4 201) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_201_b3 : check data04 dataPacked04 201 (Count.b3 201) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_201 : core data04 dataPacked04 201 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_201_a4 ?_
  refine accept mean04_201_a3 ?_
  refine accept mean04_201_b4 ?_
  refine accept mean04_201_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_202_a4 : check data04 dataPacked04 202 (Count.a4 202) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_202_a3 : check data04 dataPacked04 202 (Count.a3 202) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_202_b4 : check data04 dataPacked04 202 (Count.b4 202) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_202_b3 : check data04 dataPacked04 202 (Count.b3 202) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_202 : core data04 dataPacked04 202 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_202_a4 ?_
  refine accept mean04_202_a3 ?_
  refine accept mean04_202_b4 ?_
  refine accept mean04_202_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_203_a4 : check data04 dataPacked04 203 (Count.a4 203) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_203_a3 : check data04 dataPacked04 203 (Count.a3 203) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_203_b4 : check data04 dataPacked04 203 (Count.b4 203) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_203_b3 : check data04 dataPacked04 203 (Count.b3 203) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_203 : core data04 dataPacked04 203 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_203_a4 ?_
  refine accept mean04_203_a3 ?_
  refine accept mean04_203_b4 ?_
  refine accept mean04_203_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_204_a4 : check data04 dataPacked04 204 (Count.a4 204) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_204_a3 : check data04 dataPacked04 204 (Count.a3 204) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_204_b4 : check data04 dataPacked04 204 (Count.b4 204) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_204_b3 : check data04 dataPacked04 204 (Count.b3 204) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_204 : core data04 dataPacked04 204 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_204_a4 ?_
  refine accept mean04_204_a3 ?_
  refine accept mean04_204_b4 ?_
  refine accept mean04_204_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_205_a4 : check data04 dataPacked04 205 (Count.a4 205) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_205_a3 : check data04 dataPacked04 205 (Count.a3 205) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_205_b4 : check data04 dataPacked04 205 (Count.b4 205) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_205_b3 : check data04 dataPacked04 205 (Count.b3 205) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_205 : core data04 dataPacked04 205 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_205_a4 ?_
  refine accept mean04_205_a3 ?_
  refine accept mean04_205_b4 ?_
  refine accept mean04_205_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_206_a4 : check data04 dataPacked04 206 (Count.a4 206) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_206_a3 : check data04 dataPacked04 206 (Count.a3 206) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_206_b4 : check data04 dataPacked04 206 (Count.b4 206) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_206_b3 : check data04 dataPacked04 206 (Count.b3 206) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_206 : core data04 dataPacked04 206 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_206_a4 ?_
  refine accept mean04_206_a3 ?_
  refine accept mean04_206_b4 ?_
  refine accept mean04_206_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_207_a4 : check data04 dataPacked04 207 (Count.a4 207) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_207_a3 : check data04 dataPacked04 207 (Count.a3 207) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_207_b4 : check data04 dataPacked04 207 (Count.b4 207) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_207_b3 : check data04 dataPacked04 207 (Count.b3 207) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_207 : core data04 dataPacked04 207 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_207_a4 ?_
  refine accept mean04_207_a3 ?_
  refine accept mean04_207_b4 ?_
  refine accept mean04_207_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE04V200 : Segment data04 dataPacked04 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean04_200)
  (single mean04_201))
  (join 202 1 1
  (single mean04_202)
  (single mean04_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean04_204)
  (single mean04_205))
  (join 206 1 1
  (single mean04_206)
  (single mean04_207))))

end Reservations.Exterior.CertKernel.Ultra
