import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData08

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean08_000_a4 : check data08 dataPacked08 0 (Count.a4 0) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_000_a3 : check data08 dataPacked08 0 (Count.a3 0) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_000_a2 : check data08 dataPacked08 0 (Count.a2 0) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_000_a1 : check data08 dataPacked08 0 (Count.a1 0) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_000 : core data08 dataPacked08 0 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_000_a4 ?_
  refine accept mean08_000_a3 ?_
  refine accept mean08_000_a2 ?_
  refine accept mean08_000_a1 ?_
  simp

private theorem mean08_001_a4 : check data08 dataPacked08 1 (Count.a4 1) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_001_a3 : check data08 dataPacked08 1 (Count.a3 1) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_001_a2 : check data08 dataPacked08 1 (Count.a2 1) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_001_a1 : check data08 dataPacked08 1 (Count.a1 1) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_001 : core data08 dataPacked08 1 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_001_a4 ?_
  refine accept mean08_001_a3 ?_
  refine accept mean08_001_a2 ?_
  refine accept mean08_001_a1 ?_
  simp

private theorem mean08_002_a4 : check data08 dataPacked08 2 (Count.a4 2) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_002_a3 : check data08 dataPacked08 2 (Count.a3 2) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_002_a2 : check data08 dataPacked08 2 (Count.a2 2) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_002_a1 : check data08 dataPacked08 2 (Count.a1 2) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_002 : core data08 dataPacked08 2 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_002_a4 ?_
  refine accept mean08_002_a3 ?_
  refine accept mean08_002_a2 ?_
  refine accept mean08_002_a1 ?_
  simp

private theorem mean08_003_a4 : check data08 dataPacked08 3 (Count.a4 3) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_003_a3 : check data08 dataPacked08 3 (Count.a3 3) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_003_a2 : check data08 dataPacked08 3 (Count.a2 3) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_003_a1 : check data08 dataPacked08 3 (Count.a1 3) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_003 : core data08 dataPacked08 3 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_003_a4 ?_
  refine accept mean08_003_a3 ?_
  refine accept mean08_003_a2 ?_
  refine accept mean08_003_a1 ?_
  simp

private theorem mean08_004_a4 : check data08 dataPacked08 4 (Count.a4 4) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_004_a3 : check data08 dataPacked08 4 (Count.a3 4) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_004_a2 : check data08 dataPacked08 4 (Count.a2 4) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_004_a1 : check data08 dataPacked08 4 (Count.a1 4) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_004 : core data08 dataPacked08 4 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_004_a4 ?_
  refine accept mean08_004_a3 ?_
  refine accept mean08_004_a2 ?_
  refine accept mean08_004_a1 ?_
  simp

private theorem mean08_005_a4 : check data08 dataPacked08 5 (Count.a4 5) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_005_a3 : check data08 dataPacked08 5 (Count.a3 5) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_005_a2 : check data08 dataPacked08 5 (Count.a2 5) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_005_a1 : check data08 dataPacked08 5 (Count.a1 5) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_005 : core data08 dataPacked08 5 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_005_a4 ?_
  refine accept mean08_005_a3 ?_
  refine accept mean08_005_a2 ?_
  refine accept mean08_005_a1 ?_
  simp

private theorem mean08_006_a4 : check data08 dataPacked08 6 (Count.a4 6) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_006_a3 : check data08 dataPacked08 6 (Count.a3 6) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_006_a2 : check data08 dataPacked08 6 (Count.a2 6) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_006_a1 : check data08 dataPacked08 6 (Count.a1 6) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_006 : core data08 dataPacked08 6 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_006_a4 ?_
  refine accept mean08_006_a3 ?_
  refine accept mean08_006_a2 ?_
  refine accept mean08_006_a1 ?_
  simp

private theorem mean08_007_a4 : check data08 dataPacked08 7 (Count.a4 7) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_007_a3 : check data08 dataPacked08 7 (Count.a3 7) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_007_a2 : check data08 dataPacked08 7 (Count.a2 7) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_007_a1 : check data08 dataPacked08 7 (Count.a1 7) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_007 : core data08 dataPacked08 7 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_007_a4 ?_
  refine accept mean08_007_a3 ?_
  refine accept mean08_007_a2 ?_
  refine accept mean08_007_a1 ?_
  simp

theorem spanE08V000 : Segment data08 dataPacked08 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean08_000)
  (single mean08_001))
  (join 2 1 1
  (single mean08_002)
  (single mean08_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean08_004)
  (single mean08_005))
  (join 6 1 1
  (single mean08_006)
  (single mean08_007))))

end Reservations.Exterior.CertKernel.Ultra
