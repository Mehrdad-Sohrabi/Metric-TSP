import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData04

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean04_112_a4 : check data04 dataPacked04 112 (Count.a4 112) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_112_a3 : check data04 dataPacked04 112 (Count.a3 112) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_112_a2 : check data04 dataPacked04 112 (Count.a2 112) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_112_b4 : check data04 dataPacked04 112 (Count.b4 112) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_112_b3 : check data04 dataPacked04 112 (Count.b3 112) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_112_b2 : check data04 dataPacked04 112 (Count.b2 112) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_112 : core data04 dataPacked04 112 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_112_a4 ?_
  refine accept mean04_112_a3 ?_
  refine accept mean04_112_a2 ?_
  refine accept mean04_112_b4 ?_
  refine accept mean04_112_b3 ?_
  refine accept mean04_112_b2 ?_
  simp

private theorem mean04_113_a4 : check data04 dataPacked04 113 (Count.a4 113) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_113_a3 : check data04 dataPacked04 113 (Count.a3 113) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_113_a2 : check data04 dataPacked04 113 (Count.a2 113) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_113_b4 : check data04 dataPacked04 113 (Count.b4 113) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_113_b3 : check data04 dataPacked04 113 (Count.b3 113) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_113_b2 : check data04 dataPacked04 113 (Count.b2 113) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_113 : core data04 dataPacked04 113 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_113_a4 ?_
  refine accept mean04_113_a3 ?_
  refine accept mean04_113_a2 ?_
  refine accept mean04_113_b4 ?_
  refine accept mean04_113_b3 ?_
  refine accept mean04_113_b2 ?_
  simp

private theorem mean04_114_a4 : check data04 dataPacked04 114 (Count.a4 114) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_114_a3 : check data04 dataPacked04 114 (Count.a3 114) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_114_a2 : check data04 dataPacked04 114 (Count.a2 114) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_114_b4 : check data04 dataPacked04 114 (Count.b4 114) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_114_b3 : check data04 dataPacked04 114 (Count.b3 114) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_114_b2 : check data04 dataPacked04 114 (Count.b2 114) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_114 : core data04 dataPacked04 114 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_114_a4 ?_
  refine accept mean04_114_a3 ?_
  refine accept mean04_114_a2 ?_
  refine accept mean04_114_b4 ?_
  refine accept mean04_114_b3 ?_
  refine accept mean04_114_b2 ?_
  simp

private theorem mean04_115_a4 : check data04 dataPacked04 115 (Count.a4 115) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_115_a3 : check data04 dataPacked04 115 (Count.a3 115) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_115_a2 : check data04 dataPacked04 115 (Count.a2 115) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_115_b4 : check data04 dataPacked04 115 (Count.b4 115) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_115_b3 : check data04 dataPacked04 115 (Count.b3 115) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_115_b2 : check data04 dataPacked04 115 (Count.b2 115) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_115 : core data04 dataPacked04 115 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_115_a4 ?_
  refine accept mean04_115_a3 ?_
  refine accept mean04_115_a2 ?_
  refine accept mean04_115_b4 ?_
  refine accept mean04_115_b3 ?_
  refine accept mean04_115_b2 ?_
  simp

private theorem mean04_116_a4 : check data04 dataPacked04 116 (Count.a4 116) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_116_a3 : check data04 dataPacked04 116 (Count.a3 116) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_116_a2 : check data04 dataPacked04 116 (Count.a2 116) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_116_b4 : check data04 dataPacked04 116 (Count.b4 116) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_116_b3 : check data04 dataPacked04 116 (Count.b3 116) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_116_b2 : check data04 dataPacked04 116 (Count.b2 116) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_116 : core data04 dataPacked04 116 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_116_a4 ?_
  refine accept mean04_116_a3 ?_
  refine accept mean04_116_a2 ?_
  refine accept mean04_116_b4 ?_
  refine accept mean04_116_b3 ?_
  refine accept mean04_116_b2 ?_
  simp

private theorem mean04_117_a4 : check data04 dataPacked04 117 (Count.a4 117) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_117_a3 : check data04 dataPacked04 117 (Count.a3 117) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_117_a2 : check data04 dataPacked04 117 (Count.a2 117) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_117_b4 : check data04 dataPacked04 117 (Count.b4 117) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_117_b3 : check data04 dataPacked04 117 (Count.b3 117) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_117_b2 : check data04 dataPacked04 117 (Count.b2 117) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_117 : core data04 dataPacked04 117 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_117_a4 ?_
  refine accept mean04_117_a3 ?_
  refine accept mean04_117_a2 ?_
  refine accept mean04_117_b4 ?_
  refine accept mean04_117_b3 ?_
  refine accept mean04_117_b2 ?_
  simp

private theorem mean04_118_a4 : check data04 dataPacked04 118 (Count.a4 118) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_118_a3 : check data04 dataPacked04 118 (Count.a3 118) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_118_a2 : check data04 dataPacked04 118 (Count.a2 118) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_118_b4 : check data04 dataPacked04 118 (Count.b4 118) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_118_b3 : check data04 dataPacked04 118 (Count.b3 118) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_118_b2 : check data04 dataPacked04 118 (Count.b2 118) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_118 : core data04 dataPacked04 118 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_118_a4 ?_
  refine accept mean04_118_a3 ?_
  refine accept mean04_118_a2 ?_
  refine accept mean04_118_b4 ?_
  refine accept mean04_118_b3 ?_
  refine accept mean04_118_b2 ?_
  simp

private theorem mean04_119_a4 : check data04 dataPacked04 119 (Count.a4 119) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_119_a3 : check data04 dataPacked04 119 (Count.a3 119) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_119_a2 : check data04 dataPacked04 119 (Count.a2 119) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_119_b4 : check data04 dataPacked04 119 (Count.b4 119) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_119_b3 : check data04 dataPacked04 119 (Count.b3 119) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean04_119_b2 : check data04 dataPacked04 119 (Count.b2 119) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean04_119 : core data04 dataPacked04 119 = true := by
  apply List.all_eq_true.mpr
  refine accept mean04_119_a4 ?_
  refine accept mean04_119_a3 ?_
  refine accept mean04_119_a2 ?_
  refine accept mean04_119_b4 ?_
  refine accept mean04_119_b3 ?_
  refine accept mean04_119_b2 ?_
  simp

theorem spanE04V112 : Segment data04 dataPacked04 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean04_112)
  (single mean04_113))
  (join 114 1 1
  (single mean04_114)
  (single mean04_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean04_116)
  (single mean04_117))
  (join 118 1 1
  (single mean04_118)
  (single mean04_119))))

end Reservations.Exterior.CertKernel.Ultra
