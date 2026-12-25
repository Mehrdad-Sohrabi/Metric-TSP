import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData10

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean10_032_a4 : check data10 dataPacked10 32 (Count.a4 32) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_032_a3 : check data10 dataPacked10 32 (Count.a3 32) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_032_a2 : check data10 dataPacked10 32 (Count.a2 32) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_032_a1 : check data10 dataPacked10 32 (Count.a1 32) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_032 : core data10 dataPacked10 32 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_032_a4 ?_
  refine accept mean10_032_a3 ?_
  refine accept mean10_032_a2 ?_
  refine accept mean10_032_a1 ?_
  simp

private theorem mean10_033_a4 : check data10 dataPacked10 33 (Count.a4 33) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_033_a3 : check data10 dataPacked10 33 (Count.a3 33) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_033_a2 : check data10 dataPacked10 33 (Count.a2 33) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_033_a1 : check data10 dataPacked10 33 (Count.a1 33) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_033 : core data10 dataPacked10 33 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_033_a4 ?_
  refine accept mean10_033_a3 ?_
  refine accept mean10_033_a2 ?_
  refine accept mean10_033_a1 ?_
  simp

private theorem mean10_034_a4 : check data10 dataPacked10 34 (Count.a4 34) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_034_a3 : check data10 dataPacked10 34 (Count.a3 34) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_034_a2 : check data10 dataPacked10 34 (Count.a2 34) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_034_a1 : check data10 dataPacked10 34 (Count.a1 34) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_034 : core data10 dataPacked10 34 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_034_a4 ?_
  refine accept mean10_034_a3 ?_
  refine accept mean10_034_a2 ?_
  refine accept mean10_034_a1 ?_
  simp

private theorem mean10_035_a4 : check data10 dataPacked10 35 (Count.a4 35) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_035_a3 : check data10 dataPacked10 35 (Count.a3 35) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_035_a2 : check data10 dataPacked10 35 (Count.a2 35) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_035_a1 : check data10 dataPacked10 35 (Count.a1 35) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_035 : core data10 dataPacked10 35 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_035_a4 ?_
  refine accept mean10_035_a3 ?_
  refine accept mean10_035_a2 ?_
  refine accept mean10_035_a1 ?_
  simp

private theorem mean10_036_a4 : check data10 dataPacked10 36 (Count.a4 36) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_036_a3 : check data10 dataPacked10 36 (Count.a3 36) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_036_a2 : check data10 dataPacked10 36 (Count.a2 36) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_036_a1 : check data10 dataPacked10 36 (Count.a1 36) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_036 : core data10 dataPacked10 36 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_036_a4 ?_
  refine accept mean10_036_a3 ?_
  refine accept mean10_036_a2 ?_
  refine accept mean10_036_a1 ?_
  simp

private theorem mean10_037_a4 : check data10 dataPacked10 37 (Count.a4 37) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_037_a3 : check data10 dataPacked10 37 (Count.a3 37) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_037_a2 : check data10 dataPacked10 37 (Count.a2 37) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_037_a1 : check data10 dataPacked10 37 (Count.a1 37) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_037 : core data10 dataPacked10 37 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_037_a4 ?_
  refine accept mean10_037_a3 ?_
  refine accept mean10_037_a2 ?_
  refine accept mean10_037_a1 ?_
  simp

private theorem mean10_038_a4 : check data10 dataPacked10 38 (Count.a4 38) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_038_a3 : check data10 dataPacked10 38 (Count.a3 38) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_038_a2 : check data10 dataPacked10 38 (Count.a2 38) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_038_a1 : check data10 dataPacked10 38 (Count.a1 38) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_038 : core data10 dataPacked10 38 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_038_a4 ?_
  refine accept mean10_038_a3 ?_
  refine accept mean10_038_a2 ?_
  refine accept mean10_038_a1 ?_
  simp

private theorem mean10_039_a4 : check data10 dataPacked10 39 (Count.a4 39) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_039_a3 : check data10 dataPacked10 39 (Count.a3 39) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_039_a2 : check data10 dataPacked10 39 (Count.a2 39) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_039_a1 : check data10 dataPacked10 39 (Count.a1 39) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_039 : core data10 dataPacked10 39 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_039_a4 ?_
  refine accept mean10_039_a3 ?_
  refine accept mean10_039_a2 ?_
  refine accept mean10_039_a1 ?_
  simp

theorem spanE10V032 : Segment data10 dataPacked10 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean10_032)
  (single mean10_033))
  (join 34 1 1
  (single mean10_034)
  (single mean10_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean10_036)
  (single mean10_037))
  (join 38 1 1
  (single mean10_038)
  (single mean10_039))))

end Reservations.Exterior.CertKernel.Ultra
