import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData06

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean06_072_a4 : check data06 dataPacked06 72 (Count.a4 72) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_072_a3 : check data06 dataPacked06 72 (Count.a3 72) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_072_a2 : check data06 dataPacked06 72 (Count.a2 72) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_072_a1 : check data06 dataPacked06 72 (Count.a1 72) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_072 : core data06 dataPacked06 72 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_072_a4 ?_
  refine accept mean06_072_a3 ?_
  refine accept mean06_072_a2 ?_
  refine accept mean06_072_a1 ?_
  simp

private theorem mean06_073_a4 : check data06 dataPacked06 73 (Count.a4 73) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_073_a3 : check data06 dataPacked06 73 (Count.a3 73) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_073_a2 : check data06 dataPacked06 73 (Count.a2 73) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_073_a1 : check data06 dataPacked06 73 (Count.a1 73) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_073 : core data06 dataPacked06 73 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_073_a4 ?_
  refine accept mean06_073_a3 ?_
  refine accept mean06_073_a2 ?_
  refine accept mean06_073_a1 ?_
  simp

private theorem mean06_074_a4 : check data06 dataPacked06 74 (Count.a4 74) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_074_a3 : check data06 dataPacked06 74 (Count.a3 74) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_074_a2 : check data06 dataPacked06 74 (Count.a2 74) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_074_a1 : check data06 dataPacked06 74 (Count.a1 74) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_074 : core data06 dataPacked06 74 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_074_a4 ?_
  refine accept mean06_074_a3 ?_
  refine accept mean06_074_a2 ?_
  refine accept mean06_074_a1 ?_
  simp

private theorem mean06_075_a4 : check data06 dataPacked06 75 (Count.a4 75) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_075_a3 : check data06 dataPacked06 75 (Count.a3 75) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_075_a2 : check data06 dataPacked06 75 (Count.a2 75) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_075_a1 : check data06 dataPacked06 75 (Count.a1 75) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_075 : core data06 dataPacked06 75 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_075_a4 ?_
  refine accept mean06_075_a3 ?_
  refine accept mean06_075_a2 ?_
  refine accept mean06_075_a1 ?_
  simp

private theorem mean06_076_a4 : check data06 dataPacked06 76 (Count.a4 76) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_076_a3 : check data06 dataPacked06 76 (Count.a3 76) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_076_a2 : check data06 dataPacked06 76 (Count.a2 76) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_076_a1 : check data06 dataPacked06 76 (Count.a1 76) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_076 : core data06 dataPacked06 76 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_076_a4 ?_
  refine accept mean06_076_a3 ?_
  refine accept mean06_076_a2 ?_
  refine accept mean06_076_a1 ?_
  simp

private theorem mean06_077_a4 : check data06 dataPacked06 77 (Count.a4 77) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_077_a3 : check data06 dataPacked06 77 (Count.a3 77) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_077_a2 : check data06 dataPacked06 77 (Count.a2 77) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_077_a1 : check data06 dataPacked06 77 (Count.a1 77) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_077 : core data06 dataPacked06 77 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_077_a4 ?_
  refine accept mean06_077_a3 ?_
  refine accept mean06_077_a2 ?_
  refine accept mean06_077_a1 ?_
  simp

private theorem mean06_078_a4 : check data06 dataPacked06 78 (Count.a4 78) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_078_a3 : check data06 dataPacked06 78 (Count.a3 78) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_078_a2 : check data06 dataPacked06 78 (Count.a2 78) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_078_a1 : check data06 dataPacked06 78 (Count.a1 78) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_078 : core data06 dataPacked06 78 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_078_a4 ?_
  refine accept mean06_078_a3 ?_
  refine accept mean06_078_a2 ?_
  refine accept mean06_078_a1 ?_
  simp

private theorem mean06_079_a4 : check data06 dataPacked06 79 (Count.a4 79) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_079_a3 : check data06 dataPacked06 79 (Count.a3 79) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_079_a2 : check data06 dataPacked06 79 (Count.a2 79) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_079_a1 : check data06 dataPacked06 79 (Count.a1 79) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_079 : core data06 dataPacked06 79 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_079_a4 ?_
  refine accept mean06_079_a3 ?_
  refine accept mean06_079_a2 ?_
  refine accept mean06_079_a1 ?_
  simp

theorem spanE06V072 : Segment data06 dataPacked06 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean06_072)
  (single mean06_073))
  (join 74 1 1
  (single mean06_074)
  (single mean06_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean06_076)
  (single mean06_077))
  (join 78 1 1
  (single mean06_078)
  (single mean06_079))))

end Reservations.Exterior.CertKernel.Ultra
