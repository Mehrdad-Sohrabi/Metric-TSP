import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData10

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean10_048_a4 : check data10 dataPacked10 48 (Count.a4 48) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_048_a3 : check data10 dataPacked10 48 (Count.a3 48) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_048_a2 : check data10 dataPacked10 48 (Count.a2 48) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_048_a1 : check data10 dataPacked10 48 (Count.a1 48) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_048 : core data10 dataPacked10 48 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_048_a4 ?_
  refine accept mean10_048_a3 ?_
  refine accept mean10_048_a2 ?_
  refine accept mean10_048_a1 ?_
  simp

private theorem mean10_049_a4 : check data10 dataPacked10 49 (Count.a4 49) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_049_a3 : check data10 dataPacked10 49 (Count.a3 49) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_049_a2 : check data10 dataPacked10 49 (Count.a2 49) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_049_a1 : check data10 dataPacked10 49 (Count.a1 49) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_049 : core data10 dataPacked10 49 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_049_a4 ?_
  refine accept mean10_049_a3 ?_
  refine accept mean10_049_a2 ?_
  refine accept mean10_049_a1 ?_
  simp

private theorem mean10_050_a4 : check data10 dataPacked10 50 (Count.a4 50) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_050_a3 : check data10 dataPacked10 50 (Count.a3 50) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_050_a2 : check data10 dataPacked10 50 (Count.a2 50) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_050_a1 : check data10 dataPacked10 50 (Count.a1 50) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_050 : core data10 dataPacked10 50 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_050_a4 ?_
  refine accept mean10_050_a3 ?_
  refine accept mean10_050_a2 ?_
  refine accept mean10_050_a1 ?_
  simp

private theorem mean10_051_a4 : check data10 dataPacked10 51 (Count.a4 51) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_051_a3 : check data10 dataPacked10 51 (Count.a3 51) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_051_a2 : check data10 dataPacked10 51 (Count.a2 51) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_051_a1 : check data10 dataPacked10 51 (Count.a1 51) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_051 : core data10 dataPacked10 51 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_051_a4 ?_
  refine accept mean10_051_a3 ?_
  refine accept mean10_051_a2 ?_
  refine accept mean10_051_a1 ?_
  simp

private theorem mean10_052_a4 : check data10 dataPacked10 52 (Count.a4 52) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_052_a3 : check data10 dataPacked10 52 (Count.a3 52) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_052_a2 : check data10 dataPacked10 52 (Count.a2 52) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_052_a1 : check data10 dataPacked10 52 (Count.a1 52) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_052 : core data10 dataPacked10 52 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_052_a4 ?_
  refine accept mean10_052_a3 ?_
  refine accept mean10_052_a2 ?_
  refine accept mean10_052_a1 ?_
  simp

private theorem mean10_053_a4 : check data10 dataPacked10 53 (Count.a4 53) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_053_a3 : check data10 dataPacked10 53 (Count.a3 53) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_053_a2 : check data10 dataPacked10 53 (Count.a2 53) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_053_a1 : check data10 dataPacked10 53 (Count.a1 53) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_053 : core data10 dataPacked10 53 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_053_a4 ?_
  refine accept mean10_053_a3 ?_
  refine accept mean10_053_a2 ?_
  refine accept mean10_053_a1 ?_
  simp

private theorem mean10_054_a4 : check data10 dataPacked10 54 (Count.a4 54) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_054_a3 : check data10 dataPacked10 54 (Count.a3 54) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_054_a2 : check data10 dataPacked10 54 (Count.a2 54) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_054_a1 : check data10 dataPacked10 54 (Count.a1 54) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_054 : core data10 dataPacked10 54 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_054_a4 ?_
  refine accept mean10_054_a3 ?_
  refine accept mean10_054_a2 ?_
  refine accept mean10_054_a1 ?_
  simp

private theorem mean10_055_a4 : check data10 dataPacked10 55 (Count.a4 55) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_055_a3 : check data10 dataPacked10 55 (Count.a3 55) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_055_a2 : check data10 dataPacked10 55 (Count.a2 55) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean10_055_a1 : check data10 dataPacked10 55 (Count.a1 55) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean10_055 : core data10 dataPacked10 55 = true := by
  apply List.all_eq_true.mpr
  refine accept mean10_055_a4 ?_
  refine accept mean10_055_a3 ?_
  refine accept mean10_055_a2 ?_
  refine accept mean10_055_a1 ?_
  simp

theorem spanE10V048 : Segment data10 dataPacked10 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean10_048)
  (single mean10_049))
  (join 50 1 1
  (single mean10_050)
  (single mean10_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean10_052)
  (single mean10_053))
  (join 54 1 1
  (single mean10_054)
  (single mean10_055))))

end Reservations.Exterior.CertKernel.Ultra
