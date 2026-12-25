import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData19

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean19_072_a4 : check data19 dataPacked19 72 (Count.a4 72) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_072_a3 : check data19 dataPacked19 72 (Count.a3 72) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_072_a2 : check data19 dataPacked19 72 (Count.a2 72) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_072_a1 : check data19 dataPacked19 72 (Count.a1 72) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_072 : core data19 dataPacked19 72 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_072_a4 ?_
  refine accept mean19_072_a3 ?_
  refine accept mean19_072_a2 ?_
  refine accept mean19_072_a1 ?_
  simp

private theorem mean19_073_a4 : check data19 dataPacked19 73 (Count.a4 73) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_073_a3 : check data19 dataPacked19 73 (Count.a3 73) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_073_a2 : check data19 dataPacked19 73 (Count.a2 73) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_073_a1 : check data19 dataPacked19 73 (Count.a1 73) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_073 : core data19 dataPacked19 73 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_073_a4 ?_
  refine accept mean19_073_a3 ?_
  refine accept mean19_073_a2 ?_
  refine accept mean19_073_a1 ?_
  simp

private theorem mean19_074_a4 : check data19 dataPacked19 74 (Count.a4 74) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_074_a3 : check data19 dataPacked19 74 (Count.a3 74) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_074_a2 : check data19 dataPacked19 74 (Count.a2 74) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_074_a1 : check data19 dataPacked19 74 (Count.a1 74) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_074 : core data19 dataPacked19 74 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_074_a4 ?_
  refine accept mean19_074_a3 ?_
  refine accept mean19_074_a2 ?_
  refine accept mean19_074_a1 ?_
  simp

private theorem mean19_075_a4 : check data19 dataPacked19 75 (Count.a4 75) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_075_a3 : check data19 dataPacked19 75 (Count.a3 75) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_075_a2 : check data19 dataPacked19 75 (Count.a2 75) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_075_a1 : check data19 dataPacked19 75 (Count.a1 75) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_075 : core data19 dataPacked19 75 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_075_a4 ?_
  refine accept mean19_075_a3 ?_
  refine accept mean19_075_a2 ?_
  refine accept mean19_075_a1 ?_
  simp

private theorem mean19_076_a4 : check data19 dataPacked19 76 (Count.a4 76) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_076_a3 : check data19 dataPacked19 76 (Count.a3 76) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_076_a2 : check data19 dataPacked19 76 (Count.a2 76) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_076_a1 : check data19 dataPacked19 76 (Count.a1 76) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_076 : core data19 dataPacked19 76 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_076_a4 ?_
  refine accept mean19_076_a3 ?_
  refine accept mean19_076_a2 ?_
  refine accept mean19_076_a1 ?_
  simp

private theorem mean19_077_a4 : check data19 dataPacked19 77 (Count.a4 77) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_077_a3 : check data19 dataPacked19 77 (Count.a3 77) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_077_a2 : check data19 dataPacked19 77 (Count.a2 77) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_077_a1 : check data19 dataPacked19 77 (Count.a1 77) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_077 : core data19 dataPacked19 77 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_077_a4 ?_
  refine accept mean19_077_a3 ?_
  refine accept mean19_077_a2 ?_
  refine accept mean19_077_a1 ?_
  simp

private theorem mean19_078_a4 : check data19 dataPacked19 78 (Count.a4 78) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_078_a3 : check data19 dataPacked19 78 (Count.a3 78) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_078_a2 : check data19 dataPacked19 78 (Count.a2 78) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_078_a1 : check data19 dataPacked19 78 (Count.a1 78) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_078 : core data19 dataPacked19 78 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_078_a4 ?_
  refine accept mean19_078_a3 ?_
  refine accept mean19_078_a2 ?_
  refine accept mean19_078_a1 ?_
  simp

private theorem mean19_079_a4 : check data19 dataPacked19 79 (Count.a4 79) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_079_a3 : check data19 dataPacked19 79 (Count.a3 79) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_079_a2 : check data19 dataPacked19 79 (Count.a2 79) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_079_a1 : check data19 dataPacked19 79 (Count.a1 79) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_079 : core data19 dataPacked19 79 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_079_a4 ?_
  refine accept mean19_079_a3 ?_
  refine accept mean19_079_a2 ?_
  refine accept mean19_079_a1 ?_
  simp

theorem spanE19V072 : Segment data19 dataPacked19 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean19_072)
  (single mean19_073))
  (join 74 1 1
  (single mean19_074)
  (single mean19_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean19_076)
  (single mean19_077))
  (join 78 1 1
  (single mean19_078)
  (single mean19_079))))

end Reservations.Exterior.CertKernel.Ultra
