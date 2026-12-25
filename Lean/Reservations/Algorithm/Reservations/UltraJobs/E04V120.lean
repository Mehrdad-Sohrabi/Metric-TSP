import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData04

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean04_120_a4 : check data04 dataPacked04 120 (Count.a4 120) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_120_a3 : check data04 dataPacked04 120 (Count.a3 120) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_120_a2 : check data04 dataPacked04 120 (Count.a2 120) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_120_b4 : check data04 dataPacked04 120 (Count.b4 120) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_120_b3 : check data04 dataPacked04 120 (Count.b3 120) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_120_b2 : check data04 dataPacked04 120 (Count.b2 120) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_120 : core data04 dataPacked04 120 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_120_a4 ?_
  refine accept mean04_120_a3 ?_
  refine accept mean04_120_a2 ?_
  refine accept mean04_120_b4 ?_
  refine accept mean04_120_b3 ?_
  refine accept mean04_120_b2 ?_
  simp

private theorem mean04_121_a4 : check data04 dataPacked04 121 (Count.a4 121) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_121_a3 : check data04 dataPacked04 121 (Count.a3 121) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_121_a2 : check data04 dataPacked04 121 (Count.a2 121) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_121_b4 : check data04 dataPacked04 121 (Count.b4 121) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_121_b3 : check data04 dataPacked04 121 (Count.b3 121) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_121_b2 : check data04 dataPacked04 121 (Count.b2 121) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_121 : core data04 dataPacked04 121 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_121_a4 ?_
  refine accept mean04_121_a3 ?_
  refine accept mean04_121_a2 ?_
  refine accept mean04_121_b4 ?_
  refine accept mean04_121_b3 ?_
  refine accept mean04_121_b2 ?_
  simp

private theorem mean04_122_a4 : check data04 dataPacked04 122 (Count.a4 122) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_122_a3 : check data04 dataPacked04 122 (Count.a3 122) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_122_a2 : check data04 dataPacked04 122 (Count.a2 122) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_122_b4 : check data04 dataPacked04 122 (Count.b4 122) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_122_b3 : check data04 dataPacked04 122 (Count.b3 122) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_122_b2 : check data04 dataPacked04 122 (Count.b2 122) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_122 : core data04 dataPacked04 122 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_122_a4 ?_
  refine accept mean04_122_a3 ?_
  refine accept mean04_122_a2 ?_
  refine accept mean04_122_b4 ?_
  refine accept mean04_122_b3 ?_
  refine accept mean04_122_b2 ?_
  simp

private theorem mean04_123_a4 : check data04 dataPacked04 123 (Count.a4 123) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_123_a3 : check data04 dataPacked04 123 (Count.a3 123) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_123_a2 : check data04 dataPacked04 123 (Count.a2 123) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_123_b4 : check data04 dataPacked04 123 (Count.b4 123) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_123_b3 : check data04 dataPacked04 123 (Count.b3 123) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_123_b2 : check data04 dataPacked04 123 (Count.b2 123) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_123 : core data04 dataPacked04 123 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_123_a4 ?_
  refine accept mean04_123_a3 ?_
  refine accept mean04_123_a2 ?_
  refine accept mean04_123_b4 ?_
  refine accept mean04_123_b3 ?_
  refine accept mean04_123_b2 ?_
  simp

private theorem mean04_124_a4 : check data04 dataPacked04 124 (Count.a4 124) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_124_a3 : check data04 dataPacked04 124 (Count.a3 124) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_124_a2 : check data04 dataPacked04 124 (Count.a2 124) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_124_b4 : check data04 dataPacked04 124 (Count.b4 124) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_124_b3 : check data04 dataPacked04 124 (Count.b3 124) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_124_b2 : check data04 dataPacked04 124 (Count.b2 124) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_124 : core data04 dataPacked04 124 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_124_a4 ?_
  refine accept mean04_124_a3 ?_
  refine accept mean04_124_a2 ?_
  refine accept mean04_124_b4 ?_
  refine accept mean04_124_b3 ?_
  refine accept mean04_124_b2 ?_
  simp

private theorem mean04_125_a4 : check data04 dataPacked04 125 (Count.a4 125) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_125_a3 : check data04 dataPacked04 125 (Count.a3 125) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_125_a2 : check data04 dataPacked04 125 (Count.a2 125) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_125_b4 : check data04 dataPacked04 125 (Count.b4 125) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_125_b3 : check data04 dataPacked04 125 (Count.b3 125) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_125_b2 : check data04 dataPacked04 125 (Count.b2 125) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_125 : core data04 dataPacked04 125 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_125_a4 ?_
  refine accept mean04_125_a3 ?_
  refine accept mean04_125_a2 ?_
  refine accept mean04_125_b4 ?_
  refine accept mean04_125_b3 ?_
  refine accept mean04_125_b2 ?_
  simp

private theorem mean04_126_a4 : check data04 dataPacked04 126 (Count.a4 126) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_126_a3 : check data04 dataPacked04 126 (Count.a3 126) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_126_a2 : check data04 dataPacked04 126 (Count.a2 126) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_126_b4 : check data04 dataPacked04 126 (Count.b4 126) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_126_b3 : check data04 dataPacked04 126 (Count.b3 126) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_126_b2 : check data04 dataPacked04 126 (Count.b2 126) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_126 : core data04 dataPacked04 126 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_126_a4 ?_
  refine accept mean04_126_a3 ?_
  refine accept mean04_126_a2 ?_
  refine accept mean04_126_b4 ?_
  refine accept mean04_126_b3 ?_
  refine accept mean04_126_b2 ?_
  simp

private theorem mean04_127_a4 : check data04 dataPacked04 127 (Count.a4 127) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_127_a3 : check data04 dataPacked04 127 (Count.a3 127) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_127_a2 : check data04 dataPacked04 127 (Count.a2 127) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_127_b4 : check data04 dataPacked04 127 (Count.b4 127) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_127_b3 : check data04 dataPacked04 127 (Count.b3 127) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_127_b2 : check data04 dataPacked04 127 (Count.b2 127) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_127 : core data04 dataPacked04 127 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_127_a4 ?_
  refine accept mean04_127_a3 ?_
  refine accept mean04_127_a2 ?_
  refine accept mean04_127_b4 ?_
  refine accept mean04_127_b3 ?_
  refine accept mean04_127_b2 ?_
  simp

theorem spanE04V120 : Segment data04 dataPacked04 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean04_120)
  (single mean04_121))
  (join 122 1 1
  (single mean04_122)
  (single mean04_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean04_124)
  (single mean04_125))
  (join 126 1 1
  (single mean04_126)
  (single mean04_127))))

end Reservations.Exterior.CertKernel.Ultra
