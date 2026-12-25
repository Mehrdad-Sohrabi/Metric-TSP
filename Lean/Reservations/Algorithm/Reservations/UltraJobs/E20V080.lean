import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData20

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean20_080_a4 : check data20 dataPacked20 80 (Count.a4 80) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_080_a3 : check data20 dataPacked20 80 (Count.a3 80) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_080_a2 : check data20 dataPacked20 80 (Count.a2 80) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_080_a1 : check data20 dataPacked20 80 (Count.a1 80) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean20_080 : core data20 dataPacked20 80 = true := by
  apply List.all_eq_true.mpr
  refine accept mean20_080_a4 ?_
  refine accept mean20_080_a3 ?_
  refine accept mean20_080_a2 ?_
  refine accept mean20_080_a1 ?_
  simp

private theorem mean20_081_a4 : check data20 dataPacked20 81 (Count.a4 81) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_081_a3 : check data20 dataPacked20 81 (Count.a3 81) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_081_a2 : check data20 dataPacked20 81 (Count.a2 81) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_081_a1 : check data20 dataPacked20 81 (Count.a1 81) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean20_081 : core data20 dataPacked20 81 = true := by
  apply List.all_eq_true.mpr
  refine accept mean20_081_a4 ?_
  refine accept mean20_081_a3 ?_
  refine accept mean20_081_a2 ?_
  refine accept mean20_081_a1 ?_
  simp

private theorem mean20_082_a4 : check data20 dataPacked20 82 (Count.a4 82) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_082_a3 : check data20 dataPacked20 82 (Count.a3 82) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_082_a2 : check data20 dataPacked20 82 (Count.a2 82) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_082_a1 : check data20 dataPacked20 82 (Count.a1 82) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean20_082 : core data20 dataPacked20 82 = true := by
  apply List.all_eq_true.mpr
  refine accept mean20_082_a4 ?_
  refine accept mean20_082_a3 ?_
  refine accept mean20_082_a2 ?_
  refine accept mean20_082_a1 ?_
  simp

private theorem mean20_083_a4 : check data20 dataPacked20 83 (Count.a4 83) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_083_a3 : check data20 dataPacked20 83 (Count.a3 83) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_083_a2 : check data20 dataPacked20 83 (Count.a2 83) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_083_a1 : check data20 dataPacked20 83 (Count.a1 83) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean20_083 : core data20 dataPacked20 83 = true := by
  apply List.all_eq_true.mpr
  refine accept mean20_083_a4 ?_
  refine accept mean20_083_a3 ?_
  refine accept mean20_083_a2 ?_
  refine accept mean20_083_a1 ?_
  simp

private theorem mean20_084_a4 : check data20 dataPacked20 84 (Count.a4 84) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_084_a3 : check data20 dataPacked20 84 (Count.a3 84) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_084_a2 : check data20 dataPacked20 84 (Count.a2 84) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_084_a1 : check data20 dataPacked20 84 (Count.a1 84) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean20_084 : core data20 dataPacked20 84 = true := by
  apply List.all_eq_true.mpr
  refine accept mean20_084_a4 ?_
  refine accept mean20_084_a3 ?_
  refine accept mean20_084_a2 ?_
  refine accept mean20_084_a1 ?_
  simp

private theorem mean20_085_a4 : check data20 dataPacked20 85 (Count.a4 85) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_085_a3 : check data20 dataPacked20 85 (Count.a3 85) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_085_a2 : check data20 dataPacked20 85 (Count.a2 85) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_085_a1 : check data20 dataPacked20 85 (Count.a1 85) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean20_085 : core data20 dataPacked20 85 = true := by
  apply List.all_eq_true.mpr
  refine accept mean20_085_a4 ?_
  refine accept mean20_085_a3 ?_
  refine accept mean20_085_a2 ?_
  refine accept mean20_085_a1 ?_
  simp

private theorem mean20_086_a4 : check data20 dataPacked20 86 (Count.a4 86) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_086_a3 : check data20 dataPacked20 86 (Count.a3 86) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_086_a2 : check data20 dataPacked20 86 (Count.a2 86) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_086_a1 : check data20 dataPacked20 86 (Count.a1 86) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean20_086 : core data20 dataPacked20 86 = true := by
  apply List.all_eq_true.mpr
  refine accept mean20_086_a4 ?_
  refine accept mean20_086_a3 ?_
  refine accept mean20_086_a2 ?_
  refine accept mean20_086_a1 ?_
  simp

private theorem mean20_087_a4 : check data20 dataPacked20 87 (Count.a4 87) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_087_a3 : check data20 dataPacked20 87 (Count.a3 87) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_087_a2 : check data20 dataPacked20 87 (Count.a2 87) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean20_087_a1 : check data20 dataPacked20 87 (Count.a1 87) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean20_087 : core data20 dataPacked20 87 = true := by
  apply List.all_eq_true.mpr
  refine accept mean20_087_a4 ?_
  refine accept mean20_087_a3 ?_
  refine accept mean20_087_a2 ?_
  refine accept mean20_087_a1 ?_
  simp

theorem spanE20V080 : Segment data20 dataPacked20 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean20_080)
  (single mean20_081))
  (join 82 1 1
  (single mean20_082)
  (single mean20_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean20_084)
  (single mean20_085))
  (join 86 1 1
  (single mean20_086)
  (single mean20_087))))

end Reservations.Exterior.CertKernel.Ultra
