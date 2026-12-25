import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData10

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean10_072_a4 : check data10 dataPacked10 72 (Count.a4 72) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_072_a3 : check data10 dataPacked10 72 (Count.a3 72) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_072_a2 : check data10 dataPacked10 72 (Count.a2 72) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_072_a1 : check data10 dataPacked10 72 (Count.a1 72) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_072 : core data10 dataPacked10 72 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_072_a4 ?_
  refine accept mean10_072_a3 ?_
  refine accept mean10_072_a2 ?_
  refine accept mean10_072_a1 ?_
  simp

private theorem mean10_073_a4 : check data10 dataPacked10 73 (Count.a4 73) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_073_a3 : check data10 dataPacked10 73 (Count.a3 73) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_073_a2 : check data10 dataPacked10 73 (Count.a2 73) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_073_a1 : check data10 dataPacked10 73 (Count.a1 73) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_073 : core data10 dataPacked10 73 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_073_a4 ?_
  refine accept mean10_073_a3 ?_
  refine accept mean10_073_a2 ?_
  refine accept mean10_073_a1 ?_
  simp

private theorem mean10_074_a4 : check data10 dataPacked10 74 (Count.a4 74) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_074_a3 : check data10 dataPacked10 74 (Count.a3 74) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_074_a2 : check data10 dataPacked10 74 (Count.a2 74) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_074_a1 : check data10 dataPacked10 74 (Count.a1 74) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_074 : core data10 dataPacked10 74 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_074_a4 ?_
  refine accept mean10_074_a3 ?_
  refine accept mean10_074_a2 ?_
  refine accept mean10_074_a1 ?_
  simp

private theorem mean10_075_a4 : check data10 dataPacked10 75 (Count.a4 75) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_075_a3 : check data10 dataPacked10 75 (Count.a3 75) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_075_a2 : check data10 dataPacked10 75 (Count.a2 75) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_075_a1 : check data10 dataPacked10 75 (Count.a1 75) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_075 : core data10 dataPacked10 75 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_075_a4 ?_
  refine accept mean10_075_a3 ?_
  refine accept mean10_075_a2 ?_
  refine accept mean10_075_a1 ?_
  simp

private theorem mean10_076_a4 : check data10 dataPacked10 76 (Count.a4 76) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_076_a3 : check data10 dataPacked10 76 (Count.a3 76) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_076_a2 : check data10 dataPacked10 76 (Count.a2 76) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_076_a1 : check data10 dataPacked10 76 (Count.a1 76) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_076 : core data10 dataPacked10 76 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_076_a4 ?_
  refine accept mean10_076_a3 ?_
  refine accept mean10_076_a2 ?_
  refine accept mean10_076_a1 ?_
  simp

private theorem mean10_077_a4 : check data10 dataPacked10 77 (Count.a4 77) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_077_a3 : check data10 dataPacked10 77 (Count.a3 77) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_077_a2 : check data10 dataPacked10 77 (Count.a2 77) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_077_a1 : check data10 dataPacked10 77 (Count.a1 77) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_077 : core data10 dataPacked10 77 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_077_a4 ?_
  refine accept mean10_077_a3 ?_
  refine accept mean10_077_a2 ?_
  refine accept mean10_077_a1 ?_
  simp

private theorem mean10_078_a4 : check data10 dataPacked10 78 (Count.a4 78) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_078_a3 : check data10 dataPacked10 78 (Count.a3 78) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_078_a2 : check data10 dataPacked10 78 (Count.a2 78) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_078_a1 : check data10 dataPacked10 78 (Count.a1 78) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_078 : core data10 dataPacked10 78 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_078_a4 ?_
  refine accept mean10_078_a3 ?_
  refine accept mean10_078_a2 ?_
  refine accept mean10_078_a1 ?_
  simp

private theorem mean10_079_a4 : check data10 dataPacked10 79 (Count.a4 79) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_079_a3 : check data10 dataPacked10 79 (Count.a3 79) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_079_a2 : check data10 dataPacked10 79 (Count.a2 79) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_079_a1 : check data10 dataPacked10 79 (Count.a1 79) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_079 : core data10 dataPacked10 79 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_079_a4 ?_
  refine accept mean10_079_a3 ?_
  refine accept mean10_079_a2 ?_
  refine accept mean10_079_a1 ?_
  simp

theorem spanE10V072 : Segment data10 dataPacked10 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean10_072)
  (single mean10_073))
  (join 74 1 1
  (single mean10_074)
  (single mean10_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean10_076)
  (single mean10_077))
  (join 78 1 1
  (single mean10_078)
  (single mean10_079))))

end Reservations.Exterior.CertKernel.Ultra
