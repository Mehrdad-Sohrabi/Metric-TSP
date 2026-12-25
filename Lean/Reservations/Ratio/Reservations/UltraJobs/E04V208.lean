import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData04

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean04_208_a4 : check data04 dataPacked04 208 (Count.a4 208) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_208_a3 : check data04 dataPacked04 208 (Count.a3 208) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_208_b4 : check data04 dataPacked04 208 (Count.b4 208) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_208_b3 : check data04 dataPacked04 208 (Count.b3 208) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_208 : core data04 dataPacked04 208 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_208_a4 ?_
  refine accept mean04_208_a3 ?_
  refine accept mean04_208_b4 ?_
  refine accept mean04_208_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_209_a4 : check data04 dataPacked04 209 (Count.a4 209) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_209_a3 : check data04 dataPacked04 209 (Count.a3 209) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_209_b4 : check data04 dataPacked04 209 (Count.b4 209) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_209_b3 : check data04 dataPacked04 209 (Count.b3 209) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_209 : core data04 dataPacked04 209 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_209_a4 ?_
  refine accept mean04_209_a3 ?_
  refine accept mean04_209_b4 ?_
  refine accept mean04_209_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_210_a4 : check data04 dataPacked04 210 (Count.a4 210) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_210_a3 : check data04 dataPacked04 210 (Count.a3 210) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_210_b4 : check data04 dataPacked04 210 (Count.b4 210) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_210_b3 : check data04 dataPacked04 210 (Count.b3 210) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_210 : core data04 dataPacked04 210 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_210_a4 ?_
  refine accept mean04_210_a3 ?_
  refine accept mean04_210_b4 ?_
  refine accept mean04_210_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_211_a4 : check data04 dataPacked04 211 (Count.a4 211) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_211_a3 : check data04 dataPacked04 211 (Count.a3 211) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_211_b4 : check data04 dataPacked04 211 (Count.b4 211) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_211_b3 : check data04 dataPacked04 211 (Count.b3 211) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_211 : core data04 dataPacked04 211 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_211_a4 ?_
  refine accept mean04_211_a3 ?_
  refine accept mean04_211_b4 ?_
  refine accept mean04_211_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_212_a4 : check data04 dataPacked04 212 (Count.a4 212) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_212_a3 : check data04 dataPacked04 212 (Count.a3 212) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_212_b4 : check data04 dataPacked04 212 (Count.b4 212) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_212_b3 : check data04 dataPacked04 212 (Count.b3 212) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_212 : core data04 dataPacked04 212 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_212_a4 ?_
  refine accept mean04_212_a3 ?_
  refine accept mean04_212_b4 ?_
  refine accept mean04_212_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_213_a4 : check data04 dataPacked04 213 (Count.a4 213) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_213_a3 : check data04 dataPacked04 213 (Count.a3 213) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_213_b4 : check data04 dataPacked04 213 (Count.b4 213) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_213_b3 : check data04 dataPacked04 213 (Count.b3 213) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_213 : core data04 dataPacked04 213 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_213_a4 ?_
  refine accept mean04_213_a3 ?_
  refine accept mean04_213_b4 ?_
  refine accept mean04_213_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_214_a4 : check data04 dataPacked04 214 (Count.a4 214) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_214_a3 : check data04 dataPacked04 214 (Count.a3 214) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_214_b4 : check data04 dataPacked04 214 (Count.b4 214) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_214_b3 : check data04 dataPacked04 214 (Count.b3 214) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_214 : core data04 dataPacked04 214 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_214_a4 ?_
  refine accept mean04_214_a3 ?_
  refine accept mean04_214_b4 ?_
  refine accept mean04_214_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

private theorem mean04_215_a4 : check data04 dataPacked04 215 (Count.a4 215) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_215_a3 : check data04 dataPacked04 215 (Count.a3 215) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_215_b4 : check data04 dataPacked04 215 (Count.b4 215) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_215_b3 : check data04 dataPacked04 215 (Count.b3 215) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_215 : core data04 dataPacked04 215 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_215_a4 ?_
  refine accept mean04_215_a3 ?_
  refine accept mean04_215_b4 ?_
  refine accept mean04_215_b3 ?_
  simp [Count.active, Count.c3, Count.c4, Nat.blt]

theorem spanE04V208 : Segment data04 dataPacked04 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean04_208)
  (single mean04_209))
  (join 210 1 1
  (single mean04_210)
  (single mean04_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean04_212)
  (single mean04_213))
  (join 214 1 1
  (single mean04_214)
  (single mean04_215))))

end Reservations.Exterior.CertKernel.Ultra
