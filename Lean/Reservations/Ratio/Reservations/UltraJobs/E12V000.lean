import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData12

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean12_000_a4 : check data12 dataPacked12 0 (Count.a4 0) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_000_a3 : check data12 dataPacked12 0 (Count.a3 0) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_000_a2 : check data12 dataPacked12 0 (Count.a2 0) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_000_a1 : check data12 dataPacked12 0 (Count.a1 0) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_000 : core data12 dataPacked12 0 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_000_a4 ?_
  refine accept mean12_000_a3 ?_
  refine accept mean12_000_a2 ?_
  refine accept mean12_000_a1 ?_
  simp

private theorem mean12_001_a4 : check data12 dataPacked12 1 (Count.a4 1) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_001_a3 : check data12 dataPacked12 1 (Count.a3 1) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_001_a2 : check data12 dataPacked12 1 (Count.a2 1) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_001_a1 : check data12 dataPacked12 1 (Count.a1 1) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_001 : core data12 dataPacked12 1 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_001_a4 ?_
  refine accept mean12_001_a3 ?_
  refine accept mean12_001_a2 ?_
  refine accept mean12_001_a1 ?_
  simp

private theorem mean12_002_a4 : check data12 dataPacked12 2 (Count.a4 2) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_002_a3 : check data12 dataPacked12 2 (Count.a3 2) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_002_a2 : check data12 dataPacked12 2 (Count.a2 2) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_002_a1 : check data12 dataPacked12 2 (Count.a1 2) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_002 : core data12 dataPacked12 2 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_002_a4 ?_
  refine accept mean12_002_a3 ?_
  refine accept mean12_002_a2 ?_
  refine accept mean12_002_a1 ?_
  simp

private theorem mean12_003_a4 : check data12 dataPacked12 3 (Count.a4 3) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_003_a3 : check data12 dataPacked12 3 (Count.a3 3) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_003_a2 : check data12 dataPacked12 3 (Count.a2 3) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_003_a1 : check data12 dataPacked12 3 (Count.a1 3) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_003 : core data12 dataPacked12 3 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_003_a4 ?_
  refine accept mean12_003_a3 ?_
  refine accept mean12_003_a2 ?_
  refine accept mean12_003_a1 ?_
  simp

private theorem mean12_004_a4 : check data12 dataPacked12 4 (Count.a4 4) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_004_a3 : check data12 dataPacked12 4 (Count.a3 4) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_004_a2 : check data12 dataPacked12 4 (Count.a2 4) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_004_a1 : check data12 dataPacked12 4 (Count.a1 4) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_004 : core data12 dataPacked12 4 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_004_a4 ?_
  refine accept mean12_004_a3 ?_
  refine accept mean12_004_a2 ?_
  refine accept mean12_004_a1 ?_
  simp

private theorem mean12_005_a4 : check data12 dataPacked12 5 (Count.a4 5) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_005_a3 : check data12 dataPacked12 5 (Count.a3 5) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_005_a2 : check data12 dataPacked12 5 (Count.a2 5) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_005_a1 : check data12 dataPacked12 5 (Count.a1 5) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_005 : core data12 dataPacked12 5 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_005_a4 ?_
  refine accept mean12_005_a3 ?_
  refine accept mean12_005_a2 ?_
  refine accept mean12_005_a1 ?_
  simp

private theorem mean12_006_a4 : check data12 dataPacked12 6 (Count.a4 6) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_006_a3 : check data12 dataPacked12 6 (Count.a3 6) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_006_a2 : check data12 dataPacked12 6 (Count.a2 6) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_006_a1 : check data12 dataPacked12 6 (Count.a1 6) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_006 : core data12 dataPacked12 6 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_006_a4 ?_
  refine accept mean12_006_a3 ?_
  refine accept mean12_006_a2 ?_
  refine accept mean12_006_a1 ?_
  simp

private theorem mean12_007_a4 : check data12 dataPacked12 7 (Count.a4 7) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_007_a3 : check data12 dataPacked12 7 (Count.a3 7) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_007_a2 : check data12 dataPacked12 7 (Count.a2 7) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_007_a1 : check data12 dataPacked12 7 (Count.a1 7) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_007 : core data12 dataPacked12 7 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_007_a4 ?_
  refine accept mean12_007_a3 ?_
  refine accept mean12_007_a2 ?_
  refine accept mean12_007_a1 ?_
  simp

theorem spanE12V000 : Segment data12 dataPacked12 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean12_000)
  (single mean12_001))
  (join 2 1 1
  (single mean12_002)
  (single mean12_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean12_004)
  (single mean12_005))
  (join 6 1 1
  (single mean12_006)
  (single mean12_007))))

end Reservations.Exterior.CertKernel.Ultra
