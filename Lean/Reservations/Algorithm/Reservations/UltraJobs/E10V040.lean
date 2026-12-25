import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData10

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean10_040_a4 : check data10 dataPacked10 40 (Count.a4 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_040_a3 : check data10 dataPacked10 40 (Count.a3 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_040_a2 : check data10 dataPacked10 40 (Count.a2 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_040_a1 : check data10 dataPacked10 40 (Count.a1 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_040 : core data10 dataPacked10 40 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_040_a4 ?_
  refine accept mean10_040_a3 ?_
  refine accept mean10_040_a2 ?_
  refine accept mean10_040_a1 ?_
  simp

private theorem mean10_041_a4 : check data10 dataPacked10 41 (Count.a4 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_041_a3 : check data10 dataPacked10 41 (Count.a3 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_041_a2 : check data10 dataPacked10 41 (Count.a2 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_041_a1 : check data10 dataPacked10 41 (Count.a1 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_041 : core data10 dataPacked10 41 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_041_a4 ?_
  refine accept mean10_041_a3 ?_
  refine accept mean10_041_a2 ?_
  refine accept mean10_041_a1 ?_
  simp

private theorem mean10_042_a4 : check data10 dataPacked10 42 (Count.a4 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_042_a3 : check data10 dataPacked10 42 (Count.a3 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_042_a2 : check data10 dataPacked10 42 (Count.a2 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_042_a1 : check data10 dataPacked10 42 (Count.a1 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_042 : core data10 dataPacked10 42 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_042_a4 ?_
  refine accept mean10_042_a3 ?_
  refine accept mean10_042_a2 ?_
  refine accept mean10_042_a1 ?_
  simp

private theorem mean10_043_a4 : check data10 dataPacked10 43 (Count.a4 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_043_a3 : check data10 dataPacked10 43 (Count.a3 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_043_a2 : check data10 dataPacked10 43 (Count.a2 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_043_a1 : check data10 dataPacked10 43 (Count.a1 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_043 : core data10 dataPacked10 43 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_043_a4 ?_
  refine accept mean10_043_a3 ?_
  refine accept mean10_043_a2 ?_
  refine accept mean10_043_a1 ?_
  simp

private theorem mean10_044_a4 : check data10 dataPacked10 44 (Count.a4 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_044_a3 : check data10 dataPacked10 44 (Count.a3 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_044_a2 : check data10 dataPacked10 44 (Count.a2 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_044_a1 : check data10 dataPacked10 44 (Count.a1 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_044 : core data10 dataPacked10 44 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_044_a4 ?_
  refine accept mean10_044_a3 ?_
  refine accept mean10_044_a2 ?_
  refine accept mean10_044_a1 ?_
  simp

private theorem mean10_045_a4 : check data10 dataPacked10 45 (Count.a4 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_045_a3 : check data10 dataPacked10 45 (Count.a3 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_045_a2 : check data10 dataPacked10 45 (Count.a2 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_045_a1 : check data10 dataPacked10 45 (Count.a1 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_045 : core data10 dataPacked10 45 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_045_a4 ?_
  refine accept mean10_045_a3 ?_
  refine accept mean10_045_a2 ?_
  refine accept mean10_045_a1 ?_
  simp

private theorem mean10_046_a4 : check data10 dataPacked10 46 (Count.a4 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_046_a3 : check data10 dataPacked10 46 (Count.a3 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_046_a2 : check data10 dataPacked10 46 (Count.a2 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_046_a1 : check data10 dataPacked10 46 (Count.a1 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_046 : core data10 dataPacked10 46 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_046_a4 ?_
  refine accept mean10_046_a3 ?_
  refine accept mean10_046_a2 ?_
  refine accept mean10_046_a1 ?_
  simp

private theorem mean10_047_a4 : check data10 dataPacked10 47 (Count.a4 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_047_a3 : check data10 dataPacked10 47 (Count.a3 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_047_a2 : check data10 dataPacked10 47 (Count.a2 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_047_a1 : check data10 dataPacked10 47 (Count.a1 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_047 : core data10 dataPacked10 47 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_047_a4 ?_
  refine accept mean10_047_a3 ?_
  refine accept mean10_047_a2 ?_
  refine accept mean10_047_a1 ?_
  simp

theorem spanE10V040 : Segment data10 dataPacked10 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean10_040)
  (single mean10_041))
  (join 42 1 1
  (single mean10_042)
  (single mean10_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean10_044)
  (single mean10_045))
  (join 46 1 1
  (single mean10_046)
  (single mean10_047))))

end Reservations.Exterior.CertKernel.Ultra
