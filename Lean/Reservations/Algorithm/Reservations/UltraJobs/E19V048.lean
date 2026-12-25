import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData19

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean19_048_a4 : check data19 dataPacked19 48 (Count.a4 48) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_048_a3 : check data19 dataPacked19 48 (Count.a3 48) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_048_a2 : check data19 dataPacked19 48 (Count.a2 48) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_048_a1 : check data19 dataPacked19 48 (Count.a1 48) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_048 : core data19 dataPacked19 48 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_048_a4 ?_
  refine accept mean19_048_a3 ?_
  refine accept mean19_048_a2 ?_
  refine accept mean19_048_a1 ?_
  simp

private theorem mean19_049_a4 : check data19 dataPacked19 49 (Count.a4 49) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_049_a3 : check data19 dataPacked19 49 (Count.a3 49) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_049_a2 : check data19 dataPacked19 49 (Count.a2 49) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_049_a1 : check data19 dataPacked19 49 (Count.a1 49) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_049 : core data19 dataPacked19 49 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_049_a4 ?_
  refine accept mean19_049_a3 ?_
  refine accept mean19_049_a2 ?_
  refine accept mean19_049_a1 ?_
  simp

private theorem mean19_050_a4 : check data19 dataPacked19 50 (Count.a4 50) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_050_a3 : check data19 dataPacked19 50 (Count.a3 50) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_050_a2 : check data19 dataPacked19 50 (Count.a2 50) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_050_a1 : check data19 dataPacked19 50 (Count.a1 50) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_050 : core data19 dataPacked19 50 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_050_a4 ?_
  refine accept mean19_050_a3 ?_
  refine accept mean19_050_a2 ?_
  refine accept mean19_050_a1 ?_
  simp

private theorem mean19_051_a4 : check data19 dataPacked19 51 (Count.a4 51) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_051_a3 : check data19 dataPacked19 51 (Count.a3 51) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_051_a2 : check data19 dataPacked19 51 (Count.a2 51) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_051_a1 : check data19 dataPacked19 51 (Count.a1 51) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_051 : core data19 dataPacked19 51 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_051_a4 ?_
  refine accept mean19_051_a3 ?_
  refine accept mean19_051_a2 ?_
  refine accept mean19_051_a1 ?_
  simp

private theorem mean19_052_a4 : check data19 dataPacked19 52 (Count.a4 52) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_052_a3 : check data19 dataPacked19 52 (Count.a3 52) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_052_a2 : check data19 dataPacked19 52 (Count.a2 52) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_052_a1 : check data19 dataPacked19 52 (Count.a1 52) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_052 : core data19 dataPacked19 52 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_052_a4 ?_
  refine accept mean19_052_a3 ?_
  refine accept mean19_052_a2 ?_
  refine accept mean19_052_a1 ?_
  simp

private theorem mean19_053_a4 : check data19 dataPacked19 53 (Count.a4 53) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_053_a3 : check data19 dataPacked19 53 (Count.a3 53) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_053_a2 : check data19 dataPacked19 53 (Count.a2 53) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_053_a1 : check data19 dataPacked19 53 (Count.a1 53) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_053 : core data19 dataPacked19 53 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_053_a4 ?_
  refine accept mean19_053_a3 ?_
  refine accept mean19_053_a2 ?_
  refine accept mean19_053_a1 ?_
  simp

private theorem mean19_054_a4 : check data19 dataPacked19 54 (Count.a4 54) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_054_a3 : check data19 dataPacked19 54 (Count.a3 54) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_054_a2 : check data19 dataPacked19 54 (Count.a2 54) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_054_a1 : check data19 dataPacked19 54 (Count.a1 54) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_054 : core data19 dataPacked19 54 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_054_a4 ?_
  refine accept mean19_054_a3 ?_
  refine accept mean19_054_a2 ?_
  refine accept mean19_054_a1 ?_
  simp

private theorem mean19_055_a4 : check data19 dataPacked19 55 (Count.a4 55) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_055_a3 : check data19 dataPacked19 55 (Count.a3 55) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_055_a2 : check data19 dataPacked19 55 (Count.a2 55) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean19_055_a1 : check data19 dataPacked19 55 (Count.a1 55) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean19_055 : core data19 dataPacked19 55 = true := by
  apply List.all_eq_true.mpr
  refine accept mean19_055_a4 ?_
  refine accept mean19_055_a3 ?_
  refine accept mean19_055_a2 ?_
  refine accept mean19_055_a1 ?_
  simp

theorem spanE19V048 : Segment data19 dataPacked19 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean19_048)
  (single mean19_049))
  (join 50 1 1
  (single mean19_050)
  (single mean19_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean19_052)
  (single mean19_053))
  (join 54 1 1
  (single mean19_054)
  (single mean19_055))))

end Reservations.Exterior.CertKernel.Ultra
