import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData06

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean06_024_a4 : check data06 dataPacked06 24 (Count.a4 24) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_024_a3 : check data06 dataPacked06 24 (Count.a3 24) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_024_a2 : check data06 dataPacked06 24 (Count.a2 24) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_024_a1 : check data06 dataPacked06 24 (Count.a1 24) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_024 : core data06 dataPacked06 24 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_024_a4 ?_
  refine accept mean06_024_a3 ?_
  refine accept mean06_024_a2 ?_
  refine accept mean06_024_a1 ?_
  simp

private theorem mean06_025_a4 : check data06 dataPacked06 25 (Count.a4 25) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_025_a3 : check data06 dataPacked06 25 (Count.a3 25) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_025_a2 : check data06 dataPacked06 25 (Count.a2 25) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_025_a1 : check data06 dataPacked06 25 (Count.a1 25) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_025 : core data06 dataPacked06 25 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_025_a4 ?_
  refine accept mean06_025_a3 ?_
  refine accept mean06_025_a2 ?_
  refine accept mean06_025_a1 ?_
  simp

private theorem mean06_026_a4 : check data06 dataPacked06 26 (Count.a4 26) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_026_a3 : check data06 dataPacked06 26 (Count.a3 26) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_026_a2 : check data06 dataPacked06 26 (Count.a2 26) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_026_a1 : check data06 dataPacked06 26 (Count.a1 26) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_026 : core data06 dataPacked06 26 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_026_a4 ?_
  refine accept mean06_026_a3 ?_
  refine accept mean06_026_a2 ?_
  refine accept mean06_026_a1 ?_
  simp

private theorem mean06_027_a4 : check data06 dataPacked06 27 (Count.a4 27) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_027_a3 : check data06 dataPacked06 27 (Count.a3 27) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_027_a2 : check data06 dataPacked06 27 (Count.a2 27) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_027_a1 : check data06 dataPacked06 27 (Count.a1 27) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_027 : core data06 dataPacked06 27 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_027_a4 ?_
  refine accept mean06_027_a3 ?_
  refine accept mean06_027_a2 ?_
  refine accept mean06_027_a1 ?_
  simp

private theorem mean06_028_a4 : check data06 dataPacked06 28 (Count.a4 28) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_028_a3 : check data06 dataPacked06 28 (Count.a3 28) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_028_a2 : check data06 dataPacked06 28 (Count.a2 28) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_028_a1 : check data06 dataPacked06 28 (Count.a1 28) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_028 : core data06 dataPacked06 28 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_028_a4 ?_
  refine accept mean06_028_a3 ?_
  refine accept mean06_028_a2 ?_
  refine accept mean06_028_a1 ?_
  simp

private theorem mean06_029_a4 : check data06 dataPacked06 29 (Count.a4 29) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_029_a3 : check data06 dataPacked06 29 (Count.a3 29) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_029_a2 : check data06 dataPacked06 29 (Count.a2 29) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_029_a1 : check data06 dataPacked06 29 (Count.a1 29) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_029 : core data06 dataPacked06 29 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_029_a4 ?_
  refine accept mean06_029_a3 ?_
  refine accept mean06_029_a2 ?_
  refine accept mean06_029_a1 ?_
  simp

private theorem mean06_030_a4 : check data06 dataPacked06 30 (Count.a4 30) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_030_a3 : check data06 dataPacked06 30 (Count.a3 30) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_030_a2 : check data06 dataPacked06 30 (Count.a2 30) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_030_a1 : check data06 dataPacked06 30 (Count.a1 30) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_030 : core data06 dataPacked06 30 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_030_a4 ?_
  refine accept mean06_030_a3 ?_
  refine accept mean06_030_a2 ?_
  refine accept mean06_030_a1 ?_
  simp

private theorem mean06_031_a4 : check data06 dataPacked06 31 (Count.a4 31) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_031_a3 : check data06 dataPacked06 31 (Count.a3 31) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_031_a2 : check data06 dataPacked06 31 (Count.a2 31) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_031_a1 : check data06 dataPacked06 31 (Count.a1 31) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_031 : core data06 dataPacked06 31 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_031_a4 ?_
  refine accept mean06_031_a3 ?_
  refine accept mean06_031_a2 ?_
  refine accept mean06_031_a1 ?_
  simp

theorem spanE06V024 : Segment data06 dataPacked06 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean06_024)
  (single mean06_025))
  (join 26 1 1
  (single mean06_026)
  (single mean06_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean06_028)
  (single mean06_029))
  (join 30 1 1
  (single mean06_030)
  (single mean06_031))))

end Reservations.Exterior.CertKernel.Ultra
