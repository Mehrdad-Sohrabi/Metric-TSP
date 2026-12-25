import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData11

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean11_056_a4 : check data11 dataPacked11 56 (Count.a4 56) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_056_a3 : check data11 dataPacked11 56 (Count.a3 56) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_056_a2 : check data11 dataPacked11 56 (Count.a2 56) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_056_a1 : check data11 dataPacked11 56 (Count.a1 56) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean11_056 : core data11 dataPacked11 56 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_056_a4 ?_
  refine accept mean11_056_a3 ?_
  refine accept mean11_056_a2 ?_
  refine accept mean11_056_a1 ?_
  simp

private theorem mean11_057_a4 : check data11 dataPacked11 57 (Count.a4 57) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_057_a3 : check data11 dataPacked11 57 (Count.a3 57) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_057_a2 : check data11 dataPacked11 57 (Count.a2 57) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_057_a1 : check data11 dataPacked11 57 (Count.a1 57) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean11_057 : core data11 dataPacked11 57 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_057_a4 ?_
  refine accept mean11_057_a3 ?_
  refine accept mean11_057_a2 ?_
  refine accept mean11_057_a1 ?_
  simp

private theorem mean11_058_a4 : check data11 dataPacked11 58 (Count.a4 58) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_058_a3 : check data11 dataPacked11 58 (Count.a3 58) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_058_a2 : check data11 dataPacked11 58 (Count.a2 58) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_058_a1 : check data11 dataPacked11 58 (Count.a1 58) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean11_058 : core data11 dataPacked11 58 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_058_a4 ?_
  refine accept mean11_058_a3 ?_
  refine accept mean11_058_a2 ?_
  refine accept mean11_058_a1 ?_
  simp

private theorem mean11_059_a4 : check data11 dataPacked11 59 (Count.a4 59) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_059_a3 : check data11 dataPacked11 59 (Count.a3 59) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_059_a2 : check data11 dataPacked11 59 (Count.a2 59) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_059_a1 : check data11 dataPacked11 59 (Count.a1 59) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean11_059 : core data11 dataPacked11 59 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_059_a4 ?_
  refine accept mean11_059_a3 ?_
  refine accept mean11_059_a2 ?_
  refine accept mean11_059_a1 ?_
  simp

private theorem mean11_060_a4 : check data11 dataPacked11 60 (Count.a4 60) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_060_a3 : check data11 dataPacked11 60 (Count.a3 60) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_060_a2 : check data11 dataPacked11 60 (Count.a2 60) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_060_a1 : check data11 dataPacked11 60 (Count.a1 60) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean11_060 : core data11 dataPacked11 60 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_060_a4 ?_
  refine accept mean11_060_a3 ?_
  refine accept mean11_060_a2 ?_
  refine accept mean11_060_a1 ?_
  simp

private theorem mean11_061_a4 : check data11 dataPacked11 61 (Count.a4 61) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_061_a3 : check data11 dataPacked11 61 (Count.a3 61) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_061_a2 : check data11 dataPacked11 61 (Count.a2 61) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_061_a1 : check data11 dataPacked11 61 (Count.a1 61) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean11_061 : core data11 dataPacked11 61 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_061_a4 ?_
  refine accept mean11_061_a3 ?_
  refine accept mean11_061_a2 ?_
  refine accept mean11_061_a1 ?_
  simp

private theorem mean11_062_a4 : check data11 dataPacked11 62 (Count.a4 62) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_062_a3 : check data11 dataPacked11 62 (Count.a3 62) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_062_a2 : check data11 dataPacked11 62 (Count.a2 62) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_062_a1 : check data11 dataPacked11 62 (Count.a1 62) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean11_062 : core data11 dataPacked11 62 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_062_a4 ?_
  refine accept mean11_062_a3 ?_
  refine accept mean11_062_a2 ?_
  refine accept mean11_062_a1 ?_
  simp

private theorem mean11_063_a4 : check data11 dataPacked11 63 (Count.a4 63) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_063_a3 : check data11 dataPacked11 63 (Count.a3 63) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_063_a2 : check data11 dataPacked11 63 (Count.a2 63) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean11_063_a1 : check data11 dataPacked11 63 (Count.a1 63) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean11_063 : core data11 dataPacked11 63 = true := by
  apply List.all_eq_true.mpr
  refine accept mean11_063_a4 ?_
  refine accept mean11_063_a3 ?_
  refine accept mean11_063_a2 ?_
  refine accept mean11_063_a1 ?_
  simp

theorem spanE11V056 : Segment data11 dataPacked11 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean11_056)
  (single mean11_057))
  (join 58 1 1
  (single mean11_058)
  (single mean11_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean11_060)
  (single mean11_061))
  (join 62 1 1
  (single mean11_062)
  (single mean11_063))))

end Reservations.Exterior.CertKernel.Ultra
