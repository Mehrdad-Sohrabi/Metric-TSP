import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData03

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean03_024_a4 : check data03 dataPacked03 24 (Count.a4 24) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_024_a3 : check data03 dataPacked03 24 (Count.a3 24) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_024_a2 : check data03 dataPacked03 24 (Count.a2 24) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_024_a1 : check data03 dataPacked03 24 (Count.a1 24) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_024 : core data03 dataPacked03 24 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_024_a4 ?_
  refine accept mean03_024_a3 ?_
  refine accept mean03_024_a2 ?_
  refine accept mean03_024_a1 ?_
  simp

private theorem mean03_025_a4 : check data03 dataPacked03 25 (Count.a4 25) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_025_a3 : check data03 dataPacked03 25 (Count.a3 25) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_025_a2 : check data03 dataPacked03 25 (Count.a2 25) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_025_a1 : check data03 dataPacked03 25 (Count.a1 25) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_025 : core data03 dataPacked03 25 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_025_a4 ?_
  refine accept mean03_025_a3 ?_
  refine accept mean03_025_a2 ?_
  refine accept mean03_025_a1 ?_
  simp

private theorem mean03_026_a4 : check data03 dataPacked03 26 (Count.a4 26) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_026_a3 : check data03 dataPacked03 26 (Count.a3 26) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_026_a2 : check data03 dataPacked03 26 (Count.a2 26) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_026_a1 : check data03 dataPacked03 26 (Count.a1 26) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_026 : core data03 dataPacked03 26 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_026_a4 ?_
  refine accept mean03_026_a3 ?_
  refine accept mean03_026_a2 ?_
  refine accept mean03_026_a1 ?_
  simp

private theorem mean03_027_a4 : check data03 dataPacked03 27 (Count.a4 27) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_027_a3 : check data03 dataPacked03 27 (Count.a3 27) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_027_a2 : check data03 dataPacked03 27 (Count.a2 27) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_027_a1 : check data03 dataPacked03 27 (Count.a1 27) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_027 : core data03 dataPacked03 27 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_027_a4 ?_
  refine accept mean03_027_a3 ?_
  refine accept mean03_027_a2 ?_
  refine accept mean03_027_a1 ?_
  simp

private theorem mean03_028_a4 : check data03 dataPacked03 28 (Count.a4 28) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_028_a3 : check data03 dataPacked03 28 (Count.a3 28) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_028_a2 : check data03 dataPacked03 28 (Count.a2 28) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_028_a1 : check data03 dataPacked03 28 (Count.a1 28) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_028 : core data03 dataPacked03 28 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_028_a4 ?_
  refine accept mean03_028_a3 ?_
  refine accept mean03_028_a2 ?_
  refine accept mean03_028_a1 ?_
  simp

private theorem mean03_029_a4 : check data03 dataPacked03 29 (Count.a4 29) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_029_a3 : check data03 dataPacked03 29 (Count.a3 29) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_029_a2 : check data03 dataPacked03 29 (Count.a2 29) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_029_a1 : check data03 dataPacked03 29 (Count.a1 29) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_029 : core data03 dataPacked03 29 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_029_a4 ?_
  refine accept mean03_029_a3 ?_
  refine accept mean03_029_a2 ?_
  refine accept mean03_029_a1 ?_
  simp

private theorem mean03_030_a4 : check data03 dataPacked03 30 (Count.a4 30) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_030_a3 : check data03 dataPacked03 30 (Count.a3 30) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_030_a2 : check data03 dataPacked03 30 (Count.a2 30) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_030_a1 : check data03 dataPacked03 30 (Count.a1 30) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_030 : core data03 dataPacked03 30 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_030_a4 ?_
  refine accept mean03_030_a3 ?_
  refine accept mean03_030_a2 ?_
  refine accept mean03_030_a1 ?_
  simp

private theorem mean03_031_a4 : check data03 dataPacked03 31 (Count.a4 31) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_031_a3 : check data03 dataPacked03 31 (Count.a3 31) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_031_a2 : check data03 dataPacked03 31 (Count.a2 31) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_031_a1 : check data03 dataPacked03 31 (Count.a1 31) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_031 : core data03 dataPacked03 31 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_031_a4 ?_
  refine accept mean03_031_a3 ?_
  refine accept mean03_031_a2 ?_
  refine accept mean03_031_a1 ?_
  simp

theorem spanE03V024 : Segment data03 dataPacked03 24 8 :=
  (join 24 4 4
  (join 24 2 2
  (join 24 1 1
  (single mean03_024)
  (single mean03_025))
  (join 26 1 1
  (single mean03_026)
  (single mean03_027)))
  (join 28 2 2
  (join 28 1 1
  (single mean03_028)
  (single mean03_029))
  (join 30 1 1
  (single mean03_030)
  (single mean03_031))))

end Reservations.Exterior.CertKernel.Ultra
