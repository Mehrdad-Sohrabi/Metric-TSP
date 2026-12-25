import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData08

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean08_040_a4 : check data08 dataPacked08 40 (Count.a4 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_040_a3 : check data08 dataPacked08 40 (Count.a3 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_040_a2 : check data08 dataPacked08 40 (Count.a2 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_040_a1 : check data08 dataPacked08 40 (Count.a1 40) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_040 : core data08 dataPacked08 40 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_040_a4 ?_
  refine accept mean08_040_a3 ?_
  refine accept mean08_040_a2 ?_
  refine accept mean08_040_a1 ?_
  simp

private theorem mean08_041_a4 : check data08 dataPacked08 41 (Count.a4 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_041_a3 : check data08 dataPacked08 41 (Count.a3 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_041_a2 : check data08 dataPacked08 41 (Count.a2 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_041_a1 : check data08 dataPacked08 41 (Count.a1 41) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_041 : core data08 dataPacked08 41 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_041_a4 ?_
  refine accept mean08_041_a3 ?_
  refine accept mean08_041_a2 ?_
  refine accept mean08_041_a1 ?_
  simp

private theorem mean08_042_a4 : check data08 dataPacked08 42 (Count.a4 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_042_a3 : check data08 dataPacked08 42 (Count.a3 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_042_a2 : check data08 dataPacked08 42 (Count.a2 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_042_a1 : check data08 dataPacked08 42 (Count.a1 42) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_042 : core data08 dataPacked08 42 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_042_a4 ?_
  refine accept mean08_042_a3 ?_
  refine accept mean08_042_a2 ?_
  refine accept mean08_042_a1 ?_
  simp

private theorem mean08_043_a4 : check data08 dataPacked08 43 (Count.a4 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_043_a3 : check data08 dataPacked08 43 (Count.a3 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_043_a2 : check data08 dataPacked08 43 (Count.a2 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_043_a1 : check data08 dataPacked08 43 (Count.a1 43) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_043 : core data08 dataPacked08 43 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_043_a4 ?_
  refine accept mean08_043_a3 ?_
  refine accept mean08_043_a2 ?_
  refine accept mean08_043_a1 ?_
  simp

private theorem mean08_044_a4 : check data08 dataPacked08 44 (Count.a4 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_044_a3 : check data08 dataPacked08 44 (Count.a3 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_044_a2 : check data08 dataPacked08 44 (Count.a2 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_044_a1 : check data08 dataPacked08 44 (Count.a1 44) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_044 : core data08 dataPacked08 44 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_044_a4 ?_
  refine accept mean08_044_a3 ?_
  refine accept mean08_044_a2 ?_
  refine accept mean08_044_a1 ?_
  simp

private theorem mean08_045_a4 : check data08 dataPacked08 45 (Count.a4 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_045_a3 : check data08 dataPacked08 45 (Count.a3 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_045_a2 : check data08 dataPacked08 45 (Count.a2 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_045_a1 : check data08 dataPacked08 45 (Count.a1 45) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_045 : core data08 dataPacked08 45 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_045_a4 ?_
  refine accept mean08_045_a3 ?_
  refine accept mean08_045_a2 ?_
  refine accept mean08_045_a1 ?_
  simp

private theorem mean08_046_a4 : check data08 dataPacked08 46 (Count.a4 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_046_a3 : check data08 dataPacked08 46 (Count.a3 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_046_a2 : check data08 dataPacked08 46 (Count.a2 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_046_a1 : check data08 dataPacked08 46 (Count.a1 46) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_046 : core data08 dataPacked08 46 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_046_a4 ?_
  refine accept mean08_046_a3 ?_
  refine accept mean08_046_a2 ?_
  refine accept mean08_046_a1 ?_
  simp

private theorem mean08_047_a4 : check data08 dataPacked08 47 (Count.a4 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_047_a3 : check data08 dataPacked08 47 (Count.a3 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_047_a2 : check data08 dataPacked08 47 (Count.a2 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_047_a1 : check data08 dataPacked08 47 (Count.a1 47) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_047 : core data08 dataPacked08 47 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_047_a4 ?_
  refine accept mean08_047_a3 ?_
  refine accept mean08_047_a2 ?_
  refine accept mean08_047_a1 ?_
  simp

theorem spanE08V040 : Segment data08 dataPacked08 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean08_040)
  (single mean08_041))
  (join 42 1 1
  (single mean08_042)
  (single mean08_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean08_044)
  (single mean08_045))
  (join 46 1 1
  (single mean08_046)
  (single mean08_047))))

end Reservations.Exterior.CertKernel.Ultra
