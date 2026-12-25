import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData19

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean19_008_a4 : check data19 dataPacked19 8 (Count.a4 8) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_008_a3 : check data19 dataPacked19 8 (Count.a3 8) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_008_a2 : check data19 dataPacked19 8 (Count.a2 8) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_008_a1 : check data19 dataPacked19 8 (Count.a1 8) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_008 : core data19 dataPacked19 8 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_008_a4 ?_
  refine accept mean19_008_a3 ?_
  refine accept mean19_008_a2 ?_
  refine accept mean19_008_a1 ?_
  simp

private theorem mean19_009_a4 : check data19 dataPacked19 9 (Count.a4 9) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_009_a3 : check data19 dataPacked19 9 (Count.a3 9) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_009_a2 : check data19 dataPacked19 9 (Count.a2 9) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_009_a1 : check data19 dataPacked19 9 (Count.a1 9) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_009 : core data19 dataPacked19 9 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_009_a4 ?_
  refine accept mean19_009_a3 ?_
  refine accept mean19_009_a2 ?_
  refine accept mean19_009_a1 ?_
  simp

private theorem mean19_010_a4 : check data19 dataPacked19 10 (Count.a4 10) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_010_a3 : check data19 dataPacked19 10 (Count.a3 10) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_010_a2 : check data19 dataPacked19 10 (Count.a2 10) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_010_a1 : check data19 dataPacked19 10 (Count.a1 10) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_010 : core data19 dataPacked19 10 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_010_a4 ?_
  refine accept mean19_010_a3 ?_
  refine accept mean19_010_a2 ?_
  refine accept mean19_010_a1 ?_
  simp

private theorem mean19_011_a4 : check data19 dataPacked19 11 (Count.a4 11) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_011_a3 : check data19 dataPacked19 11 (Count.a3 11) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_011_a2 : check data19 dataPacked19 11 (Count.a2 11) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_011_a1 : check data19 dataPacked19 11 (Count.a1 11) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_011 : core data19 dataPacked19 11 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_011_a4 ?_
  refine accept mean19_011_a3 ?_
  refine accept mean19_011_a2 ?_
  refine accept mean19_011_a1 ?_
  simp

private theorem mean19_012_a4 : check data19 dataPacked19 12 (Count.a4 12) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_012_a3 : check data19 dataPacked19 12 (Count.a3 12) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_012_a2 : check data19 dataPacked19 12 (Count.a2 12) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_012_a1 : check data19 dataPacked19 12 (Count.a1 12) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_012 : core data19 dataPacked19 12 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_012_a4 ?_
  refine accept mean19_012_a3 ?_
  refine accept mean19_012_a2 ?_
  refine accept mean19_012_a1 ?_
  simp

private theorem mean19_013_a4 : check data19 dataPacked19 13 (Count.a4 13) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_013_a3 : check data19 dataPacked19 13 (Count.a3 13) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_013_a2 : check data19 dataPacked19 13 (Count.a2 13) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_013_a1 : check data19 dataPacked19 13 (Count.a1 13) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_013 : core data19 dataPacked19 13 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_013_a4 ?_
  refine accept mean19_013_a3 ?_
  refine accept mean19_013_a2 ?_
  refine accept mean19_013_a1 ?_
  simp

private theorem mean19_014_a4 : check data19 dataPacked19 14 (Count.a4 14) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_014_a3 : check data19 dataPacked19 14 (Count.a3 14) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_014_a2 : check data19 dataPacked19 14 (Count.a2 14) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_014_a1 : check data19 dataPacked19 14 (Count.a1 14) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_014 : core data19 dataPacked19 14 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_014_a4 ?_
  refine accept mean19_014_a3 ?_
  refine accept mean19_014_a2 ?_
  refine accept mean19_014_a1 ?_
  simp

private theorem mean19_015_a4 : check data19 dataPacked19 15 (Count.a4 15) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_015_a3 : check data19 dataPacked19 15 (Count.a3 15) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_015_a2 : check data19 dataPacked19 15 (Count.a2 15) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_015_a1 : check data19 dataPacked19 15 (Count.a1 15) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_015 : core data19 dataPacked19 15 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_015_a4 ?_
  refine accept mean19_015_a3 ?_
  refine accept mean19_015_a2 ?_
  refine accept mean19_015_a1 ?_
  simp

theorem spanE19V008 : Segment data19 dataPacked19 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean19_008)
  (single mean19_009))
  (join 10 1 1
  (single mean19_010)
  (single mean19_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean19_012)
  (single mean19_013))
  (join 14 1 1
  (single mean19_014)
  (single mean19_015))))

end Reservations.Exterior.CertKernel.Ultra
