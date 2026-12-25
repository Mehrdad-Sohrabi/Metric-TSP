import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData07

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean07_040_a4 : check data07 dataPacked07 40 (Count.a4 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_040_a3 : check data07 dataPacked07 40 (Count.a3 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_040_a2 : check data07 dataPacked07 40 (Count.a2 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_040_a1 : check data07 dataPacked07 40 (Count.a1 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_040 : core data07 dataPacked07 40 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_040_a4 ?_
  refine accept mean07_040_a3 ?_
  refine accept mean07_040_a2 ?_
  refine accept mean07_040_a1 ?_
  simp

private theorem mean07_041_a4 : check data07 dataPacked07 41 (Count.a4 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_041_a3 : check data07 dataPacked07 41 (Count.a3 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_041_a2 : check data07 dataPacked07 41 (Count.a2 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_041_a1 : check data07 dataPacked07 41 (Count.a1 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_041 : core data07 dataPacked07 41 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_041_a4 ?_
  refine accept mean07_041_a3 ?_
  refine accept mean07_041_a2 ?_
  refine accept mean07_041_a1 ?_
  simp

private theorem mean07_042_a4 : check data07 dataPacked07 42 (Count.a4 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_042_a3 : check data07 dataPacked07 42 (Count.a3 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_042_a2 : check data07 dataPacked07 42 (Count.a2 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_042_a1 : check data07 dataPacked07 42 (Count.a1 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_042 : core data07 dataPacked07 42 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_042_a4 ?_
  refine accept mean07_042_a3 ?_
  refine accept mean07_042_a2 ?_
  refine accept mean07_042_a1 ?_
  simp

private theorem mean07_043_a4 : check data07 dataPacked07 43 (Count.a4 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_043_a3 : check data07 dataPacked07 43 (Count.a3 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_043_a2 : check data07 dataPacked07 43 (Count.a2 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_043_a1 : check data07 dataPacked07 43 (Count.a1 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_043 : core data07 dataPacked07 43 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_043_a4 ?_
  refine accept mean07_043_a3 ?_
  refine accept mean07_043_a2 ?_
  refine accept mean07_043_a1 ?_
  simp

private theorem mean07_044_a4 : check data07 dataPacked07 44 (Count.a4 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_044_a3 : check data07 dataPacked07 44 (Count.a3 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_044_a2 : check data07 dataPacked07 44 (Count.a2 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_044_a1 : check data07 dataPacked07 44 (Count.a1 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_044 : core data07 dataPacked07 44 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_044_a4 ?_
  refine accept mean07_044_a3 ?_
  refine accept mean07_044_a2 ?_
  refine accept mean07_044_a1 ?_
  simp

private theorem mean07_045_a4 : check data07 dataPacked07 45 (Count.a4 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_045_a3 : check data07 dataPacked07 45 (Count.a3 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_045_a2 : check data07 dataPacked07 45 (Count.a2 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_045_a1 : check data07 dataPacked07 45 (Count.a1 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_045 : core data07 dataPacked07 45 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_045_a4 ?_
  refine accept mean07_045_a3 ?_
  refine accept mean07_045_a2 ?_
  refine accept mean07_045_a1 ?_
  simp

private theorem mean07_046_a4 : check data07 dataPacked07 46 (Count.a4 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_046_a3 : check data07 dataPacked07 46 (Count.a3 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_046_a2 : check data07 dataPacked07 46 (Count.a2 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_046_a1 : check data07 dataPacked07 46 (Count.a1 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_046 : core data07 dataPacked07 46 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_046_a4 ?_
  refine accept mean07_046_a3 ?_
  refine accept mean07_046_a2 ?_
  refine accept mean07_046_a1 ?_
  simp

private theorem mean07_047_a4 : check data07 dataPacked07 47 (Count.a4 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_047_a3 : check data07 dataPacked07 47 (Count.a3 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_047_a2 : check data07 dataPacked07 47 (Count.a2 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean07_047_a1 : check data07 dataPacked07 47 (Count.a1 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean07_047 : core data07 dataPacked07 47 = true := by
  apply List.all_eq_true.mpr
  refine accept mean07_047_a4 ?_
  refine accept mean07_047_a3 ?_
  refine accept mean07_047_a2 ?_
  refine accept mean07_047_a1 ?_
  simp

theorem spanE07V040 : Segment data07 dataPacked07 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean07_040)
  (single mean07_041))
  (join 42 1 1
  (single mean07_042)
  (single mean07_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean07_044)
  (single mean07_045))
  (join 46 1 1
  (single mean07_046)
  (single mean07_047))))

end Reservations.Exterior.CertKernel.Ultra
