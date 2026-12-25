import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData03

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean03_064_a4 : check data03 dataPacked03 64 (Count.a4 64) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_064_a3 : check data03 dataPacked03 64 (Count.a3 64) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_064_a2 : check data03 dataPacked03 64 (Count.a2 64) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_064_a1 : check data03 dataPacked03 64 (Count.a1 64) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_064 : core data03 dataPacked03 64 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_064_a4 ?_
  refine accept mean03_064_a3 ?_
  refine accept mean03_064_a2 ?_
  refine accept mean03_064_a1 ?_
  simp

private theorem mean03_065_a4 : check data03 dataPacked03 65 (Count.a4 65) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_065_a3 : check data03 dataPacked03 65 (Count.a3 65) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_065_a2 : check data03 dataPacked03 65 (Count.a2 65) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_065_a1 : check data03 dataPacked03 65 (Count.a1 65) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_065 : core data03 dataPacked03 65 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_065_a4 ?_
  refine accept mean03_065_a3 ?_
  refine accept mean03_065_a2 ?_
  refine accept mean03_065_a1 ?_
  simp

private theorem mean03_066_a4 : check data03 dataPacked03 66 (Count.a4 66) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_066_a3 : check data03 dataPacked03 66 (Count.a3 66) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_066_a2 : check data03 dataPacked03 66 (Count.a2 66) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_066_a1 : check data03 dataPacked03 66 (Count.a1 66) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_066 : core data03 dataPacked03 66 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_066_a4 ?_
  refine accept mean03_066_a3 ?_
  refine accept mean03_066_a2 ?_
  refine accept mean03_066_a1 ?_
  simp

private theorem mean03_067_a4 : check data03 dataPacked03 67 (Count.a4 67) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_067_a3 : check data03 dataPacked03 67 (Count.a3 67) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_067_a2 : check data03 dataPacked03 67 (Count.a2 67) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_067_a1 : check data03 dataPacked03 67 (Count.a1 67) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_067 : core data03 dataPacked03 67 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_067_a4 ?_
  refine accept mean03_067_a3 ?_
  refine accept mean03_067_a2 ?_
  refine accept mean03_067_a1 ?_
  simp

private theorem mean03_068_a4 : check data03 dataPacked03 68 (Count.a4 68) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_068_a3 : check data03 dataPacked03 68 (Count.a3 68) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_068_a2 : check data03 dataPacked03 68 (Count.a2 68) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_068_a1 : check data03 dataPacked03 68 (Count.a1 68) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_068 : core data03 dataPacked03 68 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_068_a4 ?_
  refine accept mean03_068_a3 ?_
  refine accept mean03_068_a2 ?_
  refine accept mean03_068_a1 ?_
  simp

private theorem mean03_069_a4 : check data03 dataPacked03 69 (Count.a4 69) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_069_a3 : check data03 dataPacked03 69 (Count.a3 69) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_069_a2 : check data03 dataPacked03 69 (Count.a2 69) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_069_a1 : check data03 dataPacked03 69 (Count.a1 69) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_069 : core data03 dataPacked03 69 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_069_a4 ?_
  refine accept mean03_069_a3 ?_
  refine accept mean03_069_a2 ?_
  refine accept mean03_069_a1 ?_
  simp

private theorem mean03_070_a4 : check data03 dataPacked03 70 (Count.a4 70) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_070_a3 : check data03 dataPacked03 70 (Count.a3 70) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_070_a2 : check data03 dataPacked03 70 (Count.a2 70) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_070_a1 : check data03 dataPacked03 70 (Count.a1 70) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_070 : core data03 dataPacked03 70 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_070_a4 ?_
  refine accept mean03_070_a3 ?_
  refine accept mean03_070_a2 ?_
  refine accept mean03_070_a1 ?_
  simp

private theorem mean03_071_a4 : check data03 dataPacked03 71 (Count.a4 71) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_071_a3 : check data03 dataPacked03 71 (Count.a3 71) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_071_a2 : check data03 dataPacked03 71 (Count.a2 71) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean03_071_a1 : check data03 dataPacked03 71 (Count.a1 71) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean03_071 : core data03 dataPacked03 71 = true := by
  apply List.all_eq_true.mpr
  refine accept mean03_071_a4 ?_
  refine accept mean03_071_a3 ?_
  refine accept mean03_071_a2 ?_
  refine accept mean03_071_a1 ?_
  simp

theorem spanE03V064 : Segment data03 dataPacked03 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean03_064)
  (single mean03_065))
  (join 66 1 1
  (single mean03_066)
  (single mean03_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean03_068)
  (single mean03_069))
  (join 70 1 1
  (single mean03_070)
  (single mean03_071))))

end Reservations.Exterior.CertKernel.Ultra
