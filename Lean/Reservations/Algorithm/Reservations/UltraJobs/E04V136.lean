import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData04

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean04_136_a4 : check data04 dataPacked04 136 (Count.a4 136) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_136_a3 : check data04 dataPacked04 136 (Count.a3 136) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_136_a2 : check data04 dataPacked04 136 (Count.a2 136) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_136_b4 : check data04 dataPacked04 136 (Count.b4 136) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_136_b3 : check data04 dataPacked04 136 (Count.b3 136) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_136_b2 : check data04 dataPacked04 136 (Count.b2 136) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_136 : core data04 dataPacked04 136 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_136_a4 ?_
  refine accept mean04_136_a3 ?_
  refine accept mean04_136_a2 ?_
  refine accept mean04_136_b4 ?_
  refine accept mean04_136_b3 ?_
  refine accept mean04_136_b2 ?_
  simp

private theorem mean04_137_a4 : check data04 dataPacked04 137 (Count.a4 137) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_137_a3 : check data04 dataPacked04 137 (Count.a3 137) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_137_a2 : check data04 dataPacked04 137 (Count.a2 137) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_137_b4 : check data04 dataPacked04 137 (Count.b4 137) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_137_b3 : check data04 dataPacked04 137 (Count.b3 137) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_137_b2 : check data04 dataPacked04 137 (Count.b2 137) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_137 : core data04 dataPacked04 137 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_137_a4 ?_
  refine accept mean04_137_a3 ?_
  refine accept mean04_137_a2 ?_
  refine accept mean04_137_b4 ?_
  refine accept mean04_137_b3 ?_
  refine accept mean04_137_b2 ?_
  simp

private theorem mean04_138_a4 : check data04 dataPacked04 138 (Count.a4 138) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_138_a3 : check data04 dataPacked04 138 (Count.a3 138) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_138_a2 : check data04 dataPacked04 138 (Count.a2 138) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_138_b4 : check data04 dataPacked04 138 (Count.b4 138) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_138_b3 : check data04 dataPacked04 138 (Count.b3 138) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_138_b2 : check data04 dataPacked04 138 (Count.b2 138) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_138 : core data04 dataPacked04 138 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_138_a4 ?_
  refine accept mean04_138_a3 ?_
  refine accept mean04_138_a2 ?_
  refine accept mean04_138_b4 ?_
  refine accept mean04_138_b3 ?_
  refine accept mean04_138_b2 ?_
  simp

private theorem mean04_139_a4 : check data04 dataPacked04 139 (Count.a4 139) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_139_a3 : check data04 dataPacked04 139 (Count.a3 139) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_139_a2 : check data04 dataPacked04 139 (Count.a2 139) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_139_b4 : check data04 dataPacked04 139 (Count.b4 139) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_139_b3 : check data04 dataPacked04 139 (Count.b3 139) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_139_b2 : check data04 dataPacked04 139 (Count.b2 139) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_139 : core data04 dataPacked04 139 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_139_a4 ?_
  refine accept mean04_139_a3 ?_
  refine accept mean04_139_a2 ?_
  refine accept mean04_139_b4 ?_
  refine accept mean04_139_b3 ?_
  refine accept mean04_139_b2 ?_
  simp

private theorem mean04_140_a4 : check data04 dataPacked04 140 (Count.a4 140) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_140_a3 : check data04 dataPacked04 140 (Count.a3 140) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_140_a2 : check data04 dataPacked04 140 (Count.a2 140) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_140_b4 : check data04 dataPacked04 140 (Count.b4 140) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_140_b3 : check data04 dataPacked04 140 (Count.b3 140) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_140_b2 : check data04 dataPacked04 140 (Count.b2 140) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_140 : core data04 dataPacked04 140 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_140_a4 ?_
  refine accept mean04_140_a3 ?_
  refine accept mean04_140_a2 ?_
  refine accept mean04_140_b4 ?_
  refine accept mean04_140_b3 ?_
  refine accept mean04_140_b2 ?_
  simp

private theorem mean04_141_a4 : check data04 dataPacked04 141 (Count.a4 141) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_141_a3 : check data04 dataPacked04 141 (Count.a3 141) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_141_a2 : check data04 dataPacked04 141 (Count.a2 141) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_141_b4 : check data04 dataPacked04 141 (Count.b4 141) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_141_b3 : check data04 dataPacked04 141 (Count.b3 141) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_141_b2 : check data04 dataPacked04 141 (Count.b2 141) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_141 : core data04 dataPacked04 141 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_141_a4 ?_
  refine accept mean04_141_a3 ?_
  refine accept mean04_141_a2 ?_
  refine accept mean04_141_b4 ?_
  refine accept mean04_141_b3 ?_
  refine accept mean04_141_b2 ?_
  simp

private theorem mean04_142_a4 : check data04 dataPacked04 142 (Count.a4 142) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_142_a3 : check data04 dataPacked04 142 (Count.a3 142) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_142_a2 : check data04 dataPacked04 142 (Count.a2 142) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_142_b4 : check data04 dataPacked04 142 (Count.b4 142) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_142_b3 : check data04 dataPacked04 142 (Count.b3 142) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_142_b2 : check data04 dataPacked04 142 (Count.b2 142) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_142 : core data04 dataPacked04 142 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_142_a4 ?_
  refine accept mean04_142_a3 ?_
  refine accept mean04_142_a2 ?_
  refine accept mean04_142_b4 ?_
  refine accept mean04_142_b3 ?_
  refine accept mean04_142_b2 ?_
  simp

private theorem mean04_143_a4 : check data04 dataPacked04 143 (Count.a4 143) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_143_a3 : check data04 dataPacked04 143 (Count.a3 143) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_143_a2 : check data04 dataPacked04 143 (Count.a2 143) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_143_b4 : check data04 dataPacked04 143 (Count.b4 143) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_143_b3 : check data04 dataPacked04 143 (Count.b3 143) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_143_b2 : check data04 dataPacked04 143 (Count.b2 143) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_143 : core data04 dataPacked04 143 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_143_a4 ?_
  refine accept mean04_143_a3 ?_
  refine accept mean04_143_a2 ?_
  refine accept mean04_143_b4 ?_
  refine accept mean04_143_b3 ?_
  refine accept mean04_143_b2 ?_
  simp

theorem spanE04V136 : Segment data04 dataPacked04 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean04_136)
  (single mean04_137))
  (join 138 1 1
  (single mean04_138)
  (single mean04_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean04_140)
  (single mean04_141))
  (join 142 1 1
  (single mean04_142)
  (single mean04_143))))

end Reservations.Exterior.CertKernel.Ultra
