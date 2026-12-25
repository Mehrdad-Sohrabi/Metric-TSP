import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData08

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean08_080_a4 : check data08 dataPacked08 80 (Count.a4 80) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_080_a3 : check data08 dataPacked08 80 (Count.a3 80) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_080_a2 : check data08 dataPacked08 80 (Count.a2 80) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_080_a1 : check data08 dataPacked08 80 (Count.a1 80) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_080 : core data08 dataPacked08 80 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_080_a4 ?_
  refine accept mean08_080_a3 ?_
  refine accept mean08_080_a2 ?_
  refine accept mean08_080_a1 ?_
  simp

private theorem mean08_081_a4 : check data08 dataPacked08 81 (Count.a4 81) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_081_a3 : check data08 dataPacked08 81 (Count.a3 81) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_081_a2 : check data08 dataPacked08 81 (Count.a2 81) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_081_a1 : check data08 dataPacked08 81 (Count.a1 81) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_081 : core data08 dataPacked08 81 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_081_a4 ?_
  refine accept mean08_081_a3 ?_
  refine accept mean08_081_a2 ?_
  refine accept mean08_081_a1 ?_
  simp

private theorem mean08_082_a4 : check data08 dataPacked08 82 (Count.a4 82) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_082_a3 : check data08 dataPacked08 82 (Count.a3 82) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_082_a2 : check data08 dataPacked08 82 (Count.a2 82) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_082_a1 : check data08 dataPacked08 82 (Count.a1 82) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_082 : core data08 dataPacked08 82 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_082_a4 ?_
  refine accept mean08_082_a3 ?_
  refine accept mean08_082_a2 ?_
  refine accept mean08_082_a1 ?_
  simp

private theorem mean08_083_a4 : check data08 dataPacked08 83 (Count.a4 83) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_083_a3 : check data08 dataPacked08 83 (Count.a3 83) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_083_a2 : check data08 dataPacked08 83 (Count.a2 83) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_083_a1 : check data08 dataPacked08 83 (Count.a1 83) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_083 : core data08 dataPacked08 83 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_083_a4 ?_
  refine accept mean08_083_a3 ?_
  refine accept mean08_083_a2 ?_
  refine accept mean08_083_a1 ?_
  simp

private theorem mean08_084_a4 : check data08 dataPacked08 84 (Count.a4 84) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_084_a3 : check data08 dataPacked08 84 (Count.a3 84) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_084_a2 : check data08 dataPacked08 84 (Count.a2 84) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_084_a1 : check data08 dataPacked08 84 (Count.a1 84) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_084 : core data08 dataPacked08 84 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_084_a4 ?_
  refine accept mean08_084_a3 ?_
  refine accept mean08_084_a2 ?_
  refine accept mean08_084_a1 ?_
  simp

private theorem mean08_085_a4 : check data08 dataPacked08 85 (Count.a4 85) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_085_a3 : check data08 dataPacked08 85 (Count.a3 85) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_085_a2 : check data08 dataPacked08 85 (Count.a2 85) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_085_a1 : check data08 dataPacked08 85 (Count.a1 85) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_085 : core data08 dataPacked08 85 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_085_a4 ?_
  refine accept mean08_085_a3 ?_
  refine accept mean08_085_a2 ?_
  refine accept mean08_085_a1 ?_
  simp

private theorem mean08_086_a4 : check data08 dataPacked08 86 (Count.a4 86) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_086_a3 : check data08 dataPacked08 86 (Count.a3 86) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_086_a2 : check data08 dataPacked08 86 (Count.a2 86) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_086_a1 : check data08 dataPacked08 86 (Count.a1 86) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_086 : core data08 dataPacked08 86 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_086_a4 ?_
  refine accept mean08_086_a3 ?_
  refine accept mean08_086_a2 ?_
  refine accept mean08_086_a1 ?_
  simp

private theorem mean08_087_a4 : check data08 dataPacked08 87 (Count.a4 87) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_087_a3 : check data08 dataPacked08 87 (Count.a3 87) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_087_a2 : check data08 dataPacked08 87 (Count.a2 87) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_087_a1 : check data08 dataPacked08 87 (Count.a1 87) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_087 : core data08 dataPacked08 87 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_087_a4 ?_
  refine accept mean08_087_a3 ?_
  refine accept mean08_087_a2 ?_
  refine accept mean08_087_a1 ?_
  simp

theorem spanE08V080 : Segment data08 dataPacked08 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean08_080)
  (single mean08_081))
  (join 82 1 1
  (single mean08_082)
  (single mean08_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean08_084)
  (single mean08_085))
  (join 86 1 1
  (single mean08_086)
  (single mean08_087))))

end Reservations.Exterior.CertKernel.Ultra
