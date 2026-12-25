import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData06

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean06_152_a4 : check data06 dataPacked06 152 (Count.a4 152) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_152_a3 : check data06 dataPacked06 152 (Count.a3 152) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_152_a2 : check data06 dataPacked06 152 (Count.a2 152) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_152_b4 : check data06 dataPacked06 152 (Count.b4 152) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_152_b3 : check data06 dataPacked06 152 (Count.b3 152) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_152_b2 : check data06 dataPacked06 152 (Count.b2 152) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_152 : core data06 dataPacked06 152 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_152_a4 ?_
  refine accept mean06_152_a3 ?_
  refine accept mean06_152_a2 ?_
  refine accept mean06_152_b4 ?_
  refine accept mean06_152_b3 ?_
  refine accept mean06_152_b2 ?_
  simp

private theorem mean06_153_a4 : check data06 dataPacked06 153 (Count.a4 153) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_153_a3 : check data06 dataPacked06 153 (Count.a3 153) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_153_a2 : check data06 dataPacked06 153 (Count.a2 153) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_153_b4 : check data06 dataPacked06 153 (Count.b4 153) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_153_b3 : check data06 dataPacked06 153 (Count.b3 153) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_153_b2 : check data06 dataPacked06 153 (Count.b2 153) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_153 : core data06 dataPacked06 153 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_153_a4 ?_
  refine accept mean06_153_a3 ?_
  refine accept mean06_153_a2 ?_
  refine accept mean06_153_b4 ?_
  refine accept mean06_153_b3 ?_
  refine accept mean06_153_b2 ?_
  simp

private theorem mean06_154_a4 : check data06 dataPacked06 154 (Count.a4 154) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_154_a3 : check data06 dataPacked06 154 (Count.a3 154) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_154_a2 : check data06 dataPacked06 154 (Count.a2 154) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_154_b4 : check data06 dataPacked06 154 (Count.b4 154) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_154_b3 : check data06 dataPacked06 154 (Count.b3 154) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_154_b2 : check data06 dataPacked06 154 (Count.b2 154) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_154 : core data06 dataPacked06 154 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_154_a4 ?_
  refine accept mean06_154_a3 ?_
  refine accept mean06_154_a2 ?_
  refine accept mean06_154_b4 ?_
  refine accept mean06_154_b3 ?_
  refine accept mean06_154_b2 ?_
  simp

private theorem mean06_155_a4 : check data06 dataPacked06 155 (Count.a4 155) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_155_a3 : check data06 dataPacked06 155 (Count.a3 155) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_155_a2 : check data06 dataPacked06 155 (Count.a2 155) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_155_b4 : check data06 dataPacked06 155 (Count.b4 155) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_155_b3 : check data06 dataPacked06 155 (Count.b3 155) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_155_b2 : check data06 dataPacked06 155 (Count.b2 155) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_155 : core data06 dataPacked06 155 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_155_a4 ?_
  refine accept mean06_155_a3 ?_
  refine accept mean06_155_a2 ?_
  refine accept mean06_155_b4 ?_
  refine accept mean06_155_b3 ?_
  refine accept mean06_155_b2 ?_
  simp

private theorem mean06_156_a4 : check data06 dataPacked06 156 (Count.a4 156) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_156_a3 : check data06 dataPacked06 156 (Count.a3 156) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_156_a2 : check data06 dataPacked06 156 (Count.a2 156) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_156_b4 : check data06 dataPacked06 156 (Count.b4 156) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_156_b3 : check data06 dataPacked06 156 (Count.b3 156) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_156_b2 : check data06 dataPacked06 156 (Count.b2 156) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_156 : core data06 dataPacked06 156 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_156_a4 ?_
  refine accept mean06_156_a3 ?_
  refine accept mean06_156_a2 ?_
  refine accept mean06_156_b4 ?_
  refine accept mean06_156_b3 ?_
  refine accept mean06_156_b2 ?_
  simp

private theorem mean06_157_a4 : check data06 dataPacked06 157 (Count.a4 157) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_157_a3 : check data06 dataPacked06 157 (Count.a3 157) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_157_a2 : check data06 dataPacked06 157 (Count.a2 157) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_157_b4 : check data06 dataPacked06 157 (Count.b4 157) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_157_b3 : check data06 dataPacked06 157 (Count.b3 157) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_157_b2 : check data06 dataPacked06 157 (Count.b2 157) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_157 : core data06 dataPacked06 157 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_157_a4 ?_
  refine accept mean06_157_a3 ?_
  refine accept mean06_157_a2 ?_
  refine accept mean06_157_b4 ?_
  refine accept mean06_157_b3 ?_
  refine accept mean06_157_b2 ?_
  simp

private theorem mean06_158_a4 : check data06 dataPacked06 158 (Count.a4 158) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_158_a3 : check data06 dataPacked06 158 (Count.a3 158) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_158_a2 : check data06 dataPacked06 158 (Count.a2 158) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_158_b4 : check data06 dataPacked06 158 (Count.b4 158) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_158_b3 : check data06 dataPacked06 158 (Count.b3 158) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_158_b2 : check data06 dataPacked06 158 (Count.b2 158) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_158 : core data06 dataPacked06 158 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_158_a4 ?_
  refine accept mean06_158_a3 ?_
  refine accept mean06_158_a2 ?_
  refine accept mean06_158_b4 ?_
  refine accept mean06_158_b3 ?_
  refine accept mean06_158_b2 ?_
  simp

private theorem mean06_159_a4 : check data06 dataPacked06 159 (Count.a4 159) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_159_a3 : check data06 dataPacked06 159 (Count.a3 159) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_159_a2 : check data06 dataPacked06 159 (Count.a2 159) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_159_b4 : check data06 dataPacked06 159 (Count.b4 159) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_159_b3 : check data06 dataPacked06 159 (Count.b3 159) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_159_b2 : check data06 dataPacked06 159 (Count.b2 159) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_159 : core data06 dataPacked06 159 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_159_a4 ?_
  refine accept mean06_159_a3 ?_
  refine accept mean06_159_a2 ?_
  refine accept mean06_159_b4 ?_
  refine accept mean06_159_b3 ?_
  refine accept mean06_159_b2 ?_
  simp

theorem spanE06V152 : Segment data06 dataPacked06 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean06_152)
  (single mean06_153))
  (join 154 1 1
  (single mean06_154)
  (single mean06_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean06_156)
  (single mean06_157))
  (join 158 1 1
  (single mean06_158)
  (single mean06_159))))

end Reservations.Exterior.CertKernel.Ultra
