import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData03

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean03_152_a4 : check data03 dataPacked03 152 (Count.a4 152) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_152_a3 : check data03 dataPacked03 152 (Count.a3 152) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_152_a2 : check data03 dataPacked03 152 (Count.a2 152) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_152_b4 : check data03 dataPacked03 152 (Count.b4 152) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_152_b3 : check data03 dataPacked03 152 (Count.b3 152) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_152_b2 : check data03 dataPacked03 152 (Count.b2 152) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_152 : core data03 dataPacked03 152 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_152_a4 ?_
  refine accept mean03_152_a3 ?_
  refine accept mean03_152_a2 ?_
  refine accept mean03_152_b4 ?_
  refine accept mean03_152_b3 ?_
  refine accept mean03_152_b2 ?_
  simp

private theorem mean03_153_a4 : check data03 dataPacked03 153 (Count.a4 153) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_153_a3 : check data03 dataPacked03 153 (Count.a3 153) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_153_a2 : check data03 dataPacked03 153 (Count.a2 153) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_153_b4 : check data03 dataPacked03 153 (Count.b4 153) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_153_b3 : check data03 dataPacked03 153 (Count.b3 153) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_153_b2 : check data03 dataPacked03 153 (Count.b2 153) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_153 : core data03 dataPacked03 153 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_153_a4 ?_
  refine accept mean03_153_a3 ?_
  refine accept mean03_153_a2 ?_
  refine accept mean03_153_b4 ?_
  refine accept mean03_153_b3 ?_
  refine accept mean03_153_b2 ?_
  simp

private theorem mean03_154_a4 : check data03 dataPacked03 154 (Count.a4 154) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_154_a3 : check data03 dataPacked03 154 (Count.a3 154) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_154_a2 : check data03 dataPacked03 154 (Count.a2 154) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_154_b4 : check data03 dataPacked03 154 (Count.b4 154) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_154_b3 : check data03 dataPacked03 154 (Count.b3 154) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_154_b2 : check data03 dataPacked03 154 (Count.b2 154) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_154 : core data03 dataPacked03 154 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_154_a4 ?_
  refine accept mean03_154_a3 ?_
  refine accept mean03_154_a2 ?_
  refine accept mean03_154_b4 ?_
  refine accept mean03_154_b3 ?_
  refine accept mean03_154_b2 ?_
  simp

private theorem mean03_155_a4 : check data03 dataPacked03 155 (Count.a4 155) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_155_a3 : check data03 dataPacked03 155 (Count.a3 155) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_155_a2 : check data03 dataPacked03 155 (Count.a2 155) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_155_b4 : check data03 dataPacked03 155 (Count.b4 155) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_155_b3 : check data03 dataPacked03 155 (Count.b3 155) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_155_b2 : check data03 dataPacked03 155 (Count.b2 155) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_155 : core data03 dataPacked03 155 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_155_a4 ?_
  refine accept mean03_155_a3 ?_
  refine accept mean03_155_a2 ?_
  refine accept mean03_155_b4 ?_
  refine accept mean03_155_b3 ?_
  refine accept mean03_155_b2 ?_
  simp

private theorem mean03_156_a4 : check data03 dataPacked03 156 (Count.a4 156) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_156_a3 : check data03 dataPacked03 156 (Count.a3 156) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_156_a2 : check data03 dataPacked03 156 (Count.a2 156) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_156_b4 : check data03 dataPacked03 156 (Count.b4 156) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_156_b3 : check data03 dataPacked03 156 (Count.b3 156) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_156_b2 : check data03 dataPacked03 156 (Count.b2 156) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_156 : core data03 dataPacked03 156 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_156_a4 ?_
  refine accept mean03_156_a3 ?_
  refine accept mean03_156_a2 ?_
  refine accept mean03_156_b4 ?_
  refine accept mean03_156_b3 ?_
  refine accept mean03_156_b2 ?_
  simp

private theorem mean03_157_a4 : check data03 dataPacked03 157 (Count.a4 157) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_157_a3 : check data03 dataPacked03 157 (Count.a3 157) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_157_a2 : check data03 dataPacked03 157 (Count.a2 157) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_157_b4 : check data03 dataPacked03 157 (Count.b4 157) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_157_b3 : check data03 dataPacked03 157 (Count.b3 157) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_157_b2 : check data03 dataPacked03 157 (Count.b2 157) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_157 : core data03 dataPacked03 157 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_157_a4 ?_
  refine accept mean03_157_a3 ?_
  refine accept mean03_157_a2 ?_
  refine accept mean03_157_b4 ?_
  refine accept mean03_157_b3 ?_
  refine accept mean03_157_b2 ?_
  simp

private theorem mean03_158_a4 : check data03 dataPacked03 158 (Count.a4 158) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_158_a3 : check data03 dataPacked03 158 (Count.a3 158) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_158_a2 : check data03 dataPacked03 158 (Count.a2 158) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_158_b4 : check data03 dataPacked03 158 (Count.b4 158) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_158_b3 : check data03 dataPacked03 158 (Count.b3 158) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_158_b2 : check data03 dataPacked03 158 (Count.b2 158) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_158 : core data03 dataPacked03 158 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_158_a4 ?_
  refine accept mean03_158_a3 ?_
  refine accept mean03_158_a2 ?_
  refine accept mean03_158_b4 ?_
  refine accept mean03_158_b3 ?_
  refine accept mean03_158_b2 ?_
  simp

private theorem mean03_159_a4 : check data03 dataPacked03 159 (Count.a4 159) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_159_a3 : check data03 dataPacked03 159 (Count.a3 159) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_159_a2 : check data03 dataPacked03 159 (Count.a2 159) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_159_b4 : check data03 dataPacked03 159 (Count.b4 159) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_159_b3 : check data03 dataPacked03 159 (Count.b3 159) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_159_b2 : check data03 dataPacked03 159 (Count.b2 159) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_159 : core data03 dataPacked03 159 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_159_a4 ?_
  refine accept mean03_159_a3 ?_
  refine accept mean03_159_a2 ?_
  refine accept mean03_159_b4 ?_
  refine accept mean03_159_b3 ?_
  refine accept mean03_159_b2 ?_
  simp

theorem spanE03V152 : Segment data03 dataPacked03 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean03_152)
  (single mean03_153))
  (join 154 1 1
  (single mean03_154)
  (single mean03_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean03_156)
  (single mean03_157))
  (join 158 1 1
  (single mean03_158)
  (single mean03_159))))

end Reservations.Exterior.CertKernel.Ultra
