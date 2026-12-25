import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData03

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean03_128_a4 : check data03 dataPacked03 128 (Count.a4 128) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_128_a3 : check data03 dataPacked03 128 (Count.a3 128) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_128_a2 : check data03 dataPacked03 128 (Count.a2 128) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_128_b4 : check data03 dataPacked03 128 (Count.b4 128) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_128_b3 : check data03 dataPacked03 128 (Count.b3 128) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_128_b2 : check data03 dataPacked03 128 (Count.b2 128) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_128 : core data03 dataPacked03 128 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_128_a4 ?_
  refine accept mean03_128_a3 ?_
  refine accept mean03_128_a2 ?_
  refine accept mean03_128_b4 ?_
  refine accept mean03_128_b3 ?_
  refine accept mean03_128_b2 ?_
  simp

private theorem mean03_129_a4 : check data03 dataPacked03 129 (Count.a4 129) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_129_a3 : check data03 dataPacked03 129 (Count.a3 129) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_129_a2 : check data03 dataPacked03 129 (Count.a2 129) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_129_b4 : check data03 dataPacked03 129 (Count.b4 129) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_129_b3 : check data03 dataPacked03 129 (Count.b3 129) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_129_b2 : check data03 dataPacked03 129 (Count.b2 129) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_129 : core data03 dataPacked03 129 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_129_a4 ?_
  refine accept mean03_129_a3 ?_
  refine accept mean03_129_a2 ?_
  refine accept mean03_129_b4 ?_
  refine accept mean03_129_b3 ?_
  refine accept mean03_129_b2 ?_
  simp

private theorem mean03_130_a4 : check data03 dataPacked03 130 (Count.a4 130) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_130_a3 : check data03 dataPacked03 130 (Count.a3 130) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_130_a2 : check data03 dataPacked03 130 (Count.a2 130) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_130_b4 : check data03 dataPacked03 130 (Count.b4 130) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_130_b3 : check data03 dataPacked03 130 (Count.b3 130) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_130_b2 : check data03 dataPacked03 130 (Count.b2 130) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_130 : core data03 dataPacked03 130 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_130_a4 ?_
  refine accept mean03_130_a3 ?_
  refine accept mean03_130_a2 ?_
  refine accept mean03_130_b4 ?_
  refine accept mean03_130_b3 ?_
  refine accept mean03_130_b2 ?_
  simp

private theorem mean03_131_a4 : check data03 dataPacked03 131 (Count.a4 131) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_131_a3 : check data03 dataPacked03 131 (Count.a3 131) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_131_a2 : check data03 dataPacked03 131 (Count.a2 131) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_131_b4 : check data03 dataPacked03 131 (Count.b4 131) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_131_b3 : check data03 dataPacked03 131 (Count.b3 131) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_131_b2 : check data03 dataPacked03 131 (Count.b2 131) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_131 : core data03 dataPacked03 131 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_131_a4 ?_
  refine accept mean03_131_a3 ?_
  refine accept mean03_131_a2 ?_
  refine accept mean03_131_b4 ?_
  refine accept mean03_131_b3 ?_
  refine accept mean03_131_b2 ?_
  simp

private theorem mean03_132_a4 : check data03 dataPacked03 132 (Count.a4 132) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_132_a3 : check data03 dataPacked03 132 (Count.a3 132) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_132_a2 : check data03 dataPacked03 132 (Count.a2 132) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_132_b4 : check data03 dataPacked03 132 (Count.b4 132) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_132_b3 : check data03 dataPacked03 132 (Count.b3 132) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_132_b2 : check data03 dataPacked03 132 (Count.b2 132) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_132 : core data03 dataPacked03 132 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_132_a4 ?_
  refine accept mean03_132_a3 ?_
  refine accept mean03_132_a2 ?_
  refine accept mean03_132_b4 ?_
  refine accept mean03_132_b3 ?_
  refine accept mean03_132_b2 ?_
  simp

private theorem mean03_133_a4 : check data03 dataPacked03 133 (Count.a4 133) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_133_a3 : check data03 dataPacked03 133 (Count.a3 133) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_133_a2 : check data03 dataPacked03 133 (Count.a2 133) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_133_b4 : check data03 dataPacked03 133 (Count.b4 133) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_133_b3 : check data03 dataPacked03 133 (Count.b3 133) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_133_b2 : check data03 dataPacked03 133 (Count.b2 133) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_133 : core data03 dataPacked03 133 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_133_a4 ?_
  refine accept mean03_133_a3 ?_
  refine accept mean03_133_a2 ?_
  refine accept mean03_133_b4 ?_
  refine accept mean03_133_b3 ?_
  refine accept mean03_133_b2 ?_
  simp

private theorem mean03_134_a4 : check data03 dataPacked03 134 (Count.a4 134) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_134_a3 : check data03 dataPacked03 134 (Count.a3 134) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_134_a2 : check data03 dataPacked03 134 (Count.a2 134) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_134_b4 : check data03 dataPacked03 134 (Count.b4 134) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_134_b3 : check data03 dataPacked03 134 (Count.b3 134) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_134_b2 : check data03 dataPacked03 134 (Count.b2 134) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_134 : core data03 dataPacked03 134 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_134_a4 ?_
  refine accept mean03_134_a3 ?_
  refine accept mean03_134_a2 ?_
  refine accept mean03_134_b4 ?_
  refine accept mean03_134_b3 ?_
  refine accept mean03_134_b2 ?_
  simp

private theorem mean03_135_a4 : check data03 dataPacked03 135 (Count.a4 135) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_135_a3 : check data03 dataPacked03 135 (Count.a3 135) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_135_a2 : check data03 dataPacked03 135 (Count.a2 135) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_135_b4 : check data03 dataPacked03 135 (Count.b4 135) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_135_b3 : check data03 dataPacked03 135 (Count.b3 135) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_135_b2 : check data03 dataPacked03 135 (Count.b2 135) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_135 : core data03 dataPacked03 135 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_135_a4 ?_
  refine accept mean03_135_a3 ?_
  refine accept mean03_135_a2 ?_
  refine accept mean03_135_b4 ?_
  refine accept mean03_135_b3 ?_
  refine accept mean03_135_b2 ?_
  simp

theorem spanE03V128 : Segment data03 dataPacked03 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean03_128)
  (single mean03_129))
  (join 130 1 1
  (single mean03_130)
  (single mean03_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean03_132)
  (single mean03_133))
  (join 134 1 1
  (single mean03_134)
  (single mean03_135))))

end Reservations.Exterior.CertKernel.Ultra
