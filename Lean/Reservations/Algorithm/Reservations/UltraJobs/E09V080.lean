import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData09

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean09_080_a4 : check data09 dataPacked09 80 (Count.a4 80) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_080_a3 : check data09 dataPacked09 80 (Count.a3 80) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_080_a2 : check data09 dataPacked09 80 (Count.a2 80) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_080_a1 : check data09 dataPacked09 80 (Count.a1 80) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_080 : core data09 dataPacked09 80 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_080_a4 ?_
  refine accept mean09_080_a3 ?_
  refine accept mean09_080_a2 ?_
  refine accept mean09_080_a1 ?_
  simp

private theorem mean09_081_a4 : check data09 dataPacked09 81 (Count.a4 81) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_081_a3 : check data09 dataPacked09 81 (Count.a3 81) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_081_a2 : check data09 dataPacked09 81 (Count.a2 81) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_081_a1 : check data09 dataPacked09 81 (Count.a1 81) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_081 : core data09 dataPacked09 81 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_081_a4 ?_
  refine accept mean09_081_a3 ?_
  refine accept mean09_081_a2 ?_
  refine accept mean09_081_a1 ?_
  simp

private theorem mean09_082_a4 : check data09 dataPacked09 82 (Count.a4 82) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_082_a3 : check data09 dataPacked09 82 (Count.a3 82) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_082_a2 : check data09 dataPacked09 82 (Count.a2 82) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_082_a1 : check data09 dataPacked09 82 (Count.a1 82) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_082 : core data09 dataPacked09 82 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_082_a4 ?_
  refine accept mean09_082_a3 ?_
  refine accept mean09_082_a2 ?_
  refine accept mean09_082_a1 ?_
  simp

private theorem mean09_083_a4 : check data09 dataPacked09 83 (Count.a4 83) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_083_a3 : check data09 dataPacked09 83 (Count.a3 83) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_083_a2 : check data09 dataPacked09 83 (Count.a2 83) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_083_a1 : check data09 dataPacked09 83 (Count.a1 83) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_083 : core data09 dataPacked09 83 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_083_a4 ?_
  refine accept mean09_083_a3 ?_
  refine accept mean09_083_a2 ?_
  refine accept mean09_083_a1 ?_
  simp

private theorem mean09_084_a4 : check data09 dataPacked09 84 (Count.a4 84) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_084_a3 : check data09 dataPacked09 84 (Count.a3 84) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_084_a2 : check data09 dataPacked09 84 (Count.a2 84) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_084_a1 : check data09 dataPacked09 84 (Count.a1 84) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_084 : core data09 dataPacked09 84 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_084_a4 ?_
  refine accept mean09_084_a3 ?_
  refine accept mean09_084_a2 ?_
  refine accept mean09_084_a1 ?_
  simp

private theorem mean09_085_a4 : check data09 dataPacked09 85 (Count.a4 85) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_085_a3 : check data09 dataPacked09 85 (Count.a3 85) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_085_a2 : check data09 dataPacked09 85 (Count.a2 85) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_085_a1 : check data09 dataPacked09 85 (Count.a1 85) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_085 : core data09 dataPacked09 85 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_085_a4 ?_
  refine accept mean09_085_a3 ?_
  refine accept mean09_085_a2 ?_
  refine accept mean09_085_a1 ?_
  simp

private theorem mean09_086_a4 : check data09 dataPacked09 86 (Count.a4 86) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_086_a3 : check data09 dataPacked09 86 (Count.a3 86) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_086_a2 : check data09 dataPacked09 86 (Count.a2 86) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_086_a1 : check data09 dataPacked09 86 (Count.a1 86) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_086 : core data09 dataPacked09 86 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_086_a4 ?_
  refine accept mean09_086_a3 ?_
  refine accept mean09_086_a2 ?_
  refine accept mean09_086_a1 ?_
  simp

private theorem mean09_087_a4 : check data09 dataPacked09 87 (Count.a4 87) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_087_a3 : check data09 dataPacked09 87 (Count.a3 87) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_087_a2 : check data09 dataPacked09 87 (Count.a2 87) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_087_a1 : check data09 dataPacked09 87 (Count.a1 87) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_087 : core data09 dataPacked09 87 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_087_a4 ?_
  refine accept mean09_087_a3 ?_
  refine accept mean09_087_a2 ?_
  refine accept mean09_087_a1 ?_
  simp

theorem spanE09V080 : Segment data09 dataPacked09 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean09_080)
  (single mean09_081))
  (join 82 1 1
  (single mean09_082)
  (single mean09_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean09_084)
  (single mean09_085))
  (join 86 1 1
  (single mean09_086)
  (single mean09_087))))

end Reservations.Exterior.CertKernel.Ultra
