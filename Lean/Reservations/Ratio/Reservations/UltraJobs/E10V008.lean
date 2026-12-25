import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData10

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean10_008_a4 : check data10 dataPacked10 8 (Count.a4 8) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_008_a3 : check data10 dataPacked10 8 (Count.a3 8) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_008_a2 : check data10 dataPacked10 8 (Count.a2 8) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_008_a1 : check data10 dataPacked10 8 (Count.a1 8) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_008 : core data10 dataPacked10 8 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_008_a4 ?_
  refine accept mean10_008_a3 ?_
  refine accept mean10_008_a2 ?_
  refine accept mean10_008_a1 ?_
  simp

private theorem mean10_009_a4 : check data10 dataPacked10 9 (Count.a4 9) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_009_a3 : check data10 dataPacked10 9 (Count.a3 9) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_009_a2 : check data10 dataPacked10 9 (Count.a2 9) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_009_a1 : check data10 dataPacked10 9 (Count.a1 9) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_009 : core data10 dataPacked10 9 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_009_a4 ?_
  refine accept mean10_009_a3 ?_
  refine accept mean10_009_a2 ?_
  refine accept mean10_009_a1 ?_
  simp

private theorem mean10_010_a4 : check data10 dataPacked10 10 (Count.a4 10) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_010_a3 : check data10 dataPacked10 10 (Count.a3 10) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_010_a2 : check data10 dataPacked10 10 (Count.a2 10) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_010_a1 : check data10 dataPacked10 10 (Count.a1 10) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_010 : core data10 dataPacked10 10 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_010_a4 ?_
  refine accept mean10_010_a3 ?_
  refine accept mean10_010_a2 ?_
  refine accept mean10_010_a1 ?_
  simp

private theorem mean10_011_a4 : check data10 dataPacked10 11 (Count.a4 11) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_011_a3 : check data10 dataPacked10 11 (Count.a3 11) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_011_a2 : check data10 dataPacked10 11 (Count.a2 11) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_011_a1 : check data10 dataPacked10 11 (Count.a1 11) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_011 : core data10 dataPacked10 11 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_011_a4 ?_
  refine accept mean10_011_a3 ?_
  refine accept mean10_011_a2 ?_
  refine accept mean10_011_a1 ?_
  simp

private theorem mean10_012_a4 : check data10 dataPacked10 12 (Count.a4 12) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_012_a3 : check data10 dataPacked10 12 (Count.a3 12) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_012_a2 : check data10 dataPacked10 12 (Count.a2 12) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_012_a1 : check data10 dataPacked10 12 (Count.a1 12) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_012 : core data10 dataPacked10 12 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_012_a4 ?_
  refine accept mean10_012_a3 ?_
  refine accept mean10_012_a2 ?_
  refine accept mean10_012_a1 ?_
  simp

private theorem mean10_013_a4 : check data10 dataPacked10 13 (Count.a4 13) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_013_a3 : check data10 dataPacked10 13 (Count.a3 13) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_013_a2 : check data10 dataPacked10 13 (Count.a2 13) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_013_a1 : check data10 dataPacked10 13 (Count.a1 13) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_013 : core data10 dataPacked10 13 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_013_a4 ?_
  refine accept mean10_013_a3 ?_
  refine accept mean10_013_a2 ?_
  refine accept mean10_013_a1 ?_
  simp

private theorem mean10_014_a4 : check data10 dataPacked10 14 (Count.a4 14) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_014_a3 : check data10 dataPacked10 14 (Count.a3 14) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_014_a2 : check data10 dataPacked10 14 (Count.a2 14) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_014_a1 : check data10 dataPacked10 14 (Count.a1 14) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_014 : core data10 dataPacked10 14 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_014_a4 ?_
  refine accept mean10_014_a3 ?_
  refine accept mean10_014_a2 ?_
  refine accept mean10_014_a1 ?_
  simp

private theorem mean10_015_a4 : check data10 dataPacked10 15 (Count.a4 15) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_015_a3 : check data10 dataPacked10 15 (Count.a3 15) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_015_a2 : check data10 dataPacked10 15 (Count.a2 15) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_015_a1 : check data10 dataPacked10 15 (Count.a1 15) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_015 : core data10 dataPacked10 15 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_015_a4 ?_
  refine accept mean10_015_a3 ?_
  refine accept mean10_015_a2 ?_
  refine accept mean10_015_a1 ?_
  simp

theorem spanE10V008 : Segment data10 dataPacked10 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean10_008)
  (single mean10_009))
  (join 10 1 1
  (single mean10_010)
  (single mean10_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean10_012)
  (single mean10_013))
  (join 14 1 1
  (single mean10_014)
  (single mean10_015))))

end Reservations.Exterior.CertKernel.Ultra
