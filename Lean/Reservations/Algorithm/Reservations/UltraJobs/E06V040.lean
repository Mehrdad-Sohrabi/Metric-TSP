import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData06

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean06_040_a4 : check data06 dataPacked06 40 (Count.a4 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_040_a3 : check data06 dataPacked06 40 (Count.a3 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_040_a2 : check data06 dataPacked06 40 (Count.a2 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_040_a1 : check data06 dataPacked06 40 (Count.a1 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_040 : core data06 dataPacked06 40 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_040_a4 ?_
  refine accept mean06_040_a3 ?_
  refine accept mean06_040_a2 ?_
  refine accept mean06_040_a1 ?_
  simp

private theorem mean06_041_a4 : check data06 dataPacked06 41 (Count.a4 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_041_a3 : check data06 dataPacked06 41 (Count.a3 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_041_a2 : check data06 dataPacked06 41 (Count.a2 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_041_a1 : check data06 dataPacked06 41 (Count.a1 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_041 : core data06 dataPacked06 41 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_041_a4 ?_
  refine accept mean06_041_a3 ?_
  refine accept mean06_041_a2 ?_
  refine accept mean06_041_a1 ?_
  simp

private theorem mean06_042_a4 : check data06 dataPacked06 42 (Count.a4 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_042_a3 : check data06 dataPacked06 42 (Count.a3 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_042_a2 : check data06 dataPacked06 42 (Count.a2 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_042_a1 : check data06 dataPacked06 42 (Count.a1 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_042 : core data06 dataPacked06 42 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_042_a4 ?_
  refine accept mean06_042_a3 ?_
  refine accept mean06_042_a2 ?_
  refine accept mean06_042_a1 ?_
  simp

private theorem mean06_043_a4 : check data06 dataPacked06 43 (Count.a4 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_043_a3 : check data06 dataPacked06 43 (Count.a3 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_043_a2 : check data06 dataPacked06 43 (Count.a2 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_043_a1 : check data06 dataPacked06 43 (Count.a1 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_043 : core data06 dataPacked06 43 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_043_a4 ?_
  refine accept mean06_043_a3 ?_
  refine accept mean06_043_a2 ?_
  refine accept mean06_043_a1 ?_
  simp

private theorem mean06_044_a4 : check data06 dataPacked06 44 (Count.a4 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_044_a3 : check data06 dataPacked06 44 (Count.a3 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_044_a2 : check data06 dataPacked06 44 (Count.a2 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_044_a1 : check data06 dataPacked06 44 (Count.a1 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_044 : core data06 dataPacked06 44 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_044_a4 ?_
  refine accept mean06_044_a3 ?_
  refine accept mean06_044_a2 ?_
  refine accept mean06_044_a1 ?_
  simp

private theorem mean06_045_a4 : check data06 dataPacked06 45 (Count.a4 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_045_a3 : check data06 dataPacked06 45 (Count.a3 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_045_a2 : check data06 dataPacked06 45 (Count.a2 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_045_a1 : check data06 dataPacked06 45 (Count.a1 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_045 : core data06 dataPacked06 45 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_045_a4 ?_
  refine accept mean06_045_a3 ?_
  refine accept mean06_045_a2 ?_
  refine accept mean06_045_a1 ?_
  simp

private theorem mean06_046_a4 : check data06 dataPacked06 46 (Count.a4 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_046_a3 : check data06 dataPacked06 46 (Count.a3 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_046_a2 : check data06 dataPacked06 46 (Count.a2 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_046_a1 : check data06 dataPacked06 46 (Count.a1 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_046 : core data06 dataPacked06 46 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_046_a4 ?_
  refine accept mean06_046_a3 ?_
  refine accept mean06_046_a2 ?_
  refine accept mean06_046_a1 ?_
  simp

private theorem mean06_047_a4 : check data06 dataPacked06 47 (Count.a4 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_047_a3 : check data06 dataPacked06 47 (Count.a3 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_047_a2 : check data06 dataPacked06 47 (Count.a2 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_047_a1 : check data06 dataPacked06 47 (Count.a1 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_047 : core data06 dataPacked06 47 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_047_a4 ?_
  refine accept mean06_047_a3 ?_
  refine accept mean06_047_a2 ?_
  refine accept mean06_047_a1 ?_
  simp

theorem spanE06V040 : Segment data06 dataPacked06 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean06_040)
  (single mean06_041))
  (join 42 1 1
  (single mean06_042)
  (single mean06_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean06_044)
  (single mean06_045))
  (join 46 1 1
  (single mean06_046)
  (single mean06_047))))

end Reservations.Exterior.CertKernel.Ultra
