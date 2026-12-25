import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData12

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean12_008_a4 : check data12 dataPacked12 8 (Count.a4 8) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_008_a3 : check data12 dataPacked12 8 (Count.a3 8) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_008_a2 : check data12 dataPacked12 8 (Count.a2 8) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_008_a1 : check data12 dataPacked12 8 (Count.a1 8) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_008 : core data12 dataPacked12 8 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_008_a4 ?_
  refine accept mean12_008_a3 ?_
  refine accept mean12_008_a2 ?_
  refine accept mean12_008_a1 ?_
  simp

private theorem mean12_009_a4 : check data12 dataPacked12 9 (Count.a4 9) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_009_a3 : check data12 dataPacked12 9 (Count.a3 9) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_009_a2 : check data12 dataPacked12 9 (Count.a2 9) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_009_a1 : check data12 dataPacked12 9 (Count.a1 9) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_009 : core data12 dataPacked12 9 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_009_a4 ?_
  refine accept mean12_009_a3 ?_
  refine accept mean12_009_a2 ?_
  refine accept mean12_009_a1 ?_
  simp

private theorem mean12_010_a4 : check data12 dataPacked12 10 (Count.a4 10) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_010_a3 : check data12 dataPacked12 10 (Count.a3 10) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_010_a2 : check data12 dataPacked12 10 (Count.a2 10) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_010_a1 : check data12 dataPacked12 10 (Count.a1 10) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_010 : core data12 dataPacked12 10 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_010_a4 ?_
  refine accept mean12_010_a3 ?_
  refine accept mean12_010_a2 ?_
  refine accept mean12_010_a1 ?_
  simp

private theorem mean12_011_a4 : check data12 dataPacked12 11 (Count.a4 11) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_011_a3 : check data12 dataPacked12 11 (Count.a3 11) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_011_a2 : check data12 dataPacked12 11 (Count.a2 11) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_011_a1 : check data12 dataPacked12 11 (Count.a1 11) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_011 : core data12 dataPacked12 11 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_011_a4 ?_
  refine accept mean12_011_a3 ?_
  refine accept mean12_011_a2 ?_
  refine accept mean12_011_a1 ?_
  simp

private theorem mean12_012_a4 : check data12 dataPacked12 12 (Count.a4 12) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_012_a3 : check data12 dataPacked12 12 (Count.a3 12) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_012_a2 : check data12 dataPacked12 12 (Count.a2 12) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_012_a1 : check data12 dataPacked12 12 (Count.a1 12) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_012 : core data12 dataPacked12 12 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_012_a4 ?_
  refine accept mean12_012_a3 ?_
  refine accept mean12_012_a2 ?_
  refine accept mean12_012_a1 ?_
  simp

private theorem mean12_013_a4 : check data12 dataPacked12 13 (Count.a4 13) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_013_a3 : check data12 dataPacked12 13 (Count.a3 13) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_013_a2 : check data12 dataPacked12 13 (Count.a2 13) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_013_a1 : check data12 dataPacked12 13 (Count.a1 13) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_013 : core data12 dataPacked12 13 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_013_a4 ?_
  refine accept mean12_013_a3 ?_
  refine accept mean12_013_a2 ?_
  refine accept mean12_013_a1 ?_
  simp

private theorem mean12_014_a4 : check data12 dataPacked12 14 (Count.a4 14) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_014_a3 : check data12 dataPacked12 14 (Count.a3 14) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_014_a2 : check data12 dataPacked12 14 (Count.a2 14) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_014_a1 : check data12 dataPacked12 14 (Count.a1 14) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_014 : core data12 dataPacked12 14 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_014_a4 ?_
  refine accept mean12_014_a3 ?_
  refine accept mean12_014_a2 ?_
  refine accept mean12_014_a1 ?_
  simp

private theorem mean12_015_a4 : check data12 dataPacked12 15 (Count.a4 15) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_015_a3 : check data12 dataPacked12 15 (Count.a3 15) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_015_a2 : check data12 dataPacked12 15 (Count.a2 15) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_015_a1 : check data12 dataPacked12 15 (Count.a1 15) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_015 : core data12 dataPacked12 15 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_015_a4 ?_
  refine accept mean12_015_a3 ?_
  refine accept mean12_015_a2 ?_
  refine accept mean12_015_a1 ?_
  simp

theorem spanE12V008 : Segment data12 dataPacked12 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean12_008)
  (single mean12_009))
  (join 10 1 1
  (single mean12_010)
  (single mean12_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean12_012)
  (single mean12_013))
  (join 14 1 1
  (single mean12_014)
  (single mean12_015))))

end Reservations.Exterior.CertKernel.Ultra
