import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData08

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean08_056_a4 : check data08 dataPacked08 56 (Count.a4 56) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_056_a3 : check data08 dataPacked08 56 (Count.a3 56) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_056_a2 : check data08 dataPacked08 56 (Count.a2 56) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_056_a1 : check data08 dataPacked08 56 (Count.a1 56) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_056 : core data08 dataPacked08 56 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_056_a4 ?_
  refine accept mean08_056_a3 ?_
  refine accept mean08_056_a2 ?_
  refine accept mean08_056_a1 ?_
  simp

private theorem mean08_057_a4 : check data08 dataPacked08 57 (Count.a4 57) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_057_a3 : check data08 dataPacked08 57 (Count.a3 57) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_057_a2 : check data08 dataPacked08 57 (Count.a2 57) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_057_a1 : check data08 dataPacked08 57 (Count.a1 57) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_057 : core data08 dataPacked08 57 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_057_a4 ?_
  refine accept mean08_057_a3 ?_
  refine accept mean08_057_a2 ?_
  refine accept mean08_057_a1 ?_
  simp

private theorem mean08_058_a4 : check data08 dataPacked08 58 (Count.a4 58) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_058_a3 : check data08 dataPacked08 58 (Count.a3 58) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_058_a2 : check data08 dataPacked08 58 (Count.a2 58) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_058_a1 : check data08 dataPacked08 58 (Count.a1 58) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_058 : core data08 dataPacked08 58 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_058_a4 ?_
  refine accept mean08_058_a3 ?_
  refine accept mean08_058_a2 ?_
  refine accept mean08_058_a1 ?_
  simp

private theorem mean08_059_a4 : check data08 dataPacked08 59 (Count.a4 59) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_059_a3 : check data08 dataPacked08 59 (Count.a3 59) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_059_a2 : check data08 dataPacked08 59 (Count.a2 59) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_059_a1 : check data08 dataPacked08 59 (Count.a1 59) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_059 : core data08 dataPacked08 59 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_059_a4 ?_
  refine accept mean08_059_a3 ?_
  refine accept mean08_059_a2 ?_
  refine accept mean08_059_a1 ?_
  simp

private theorem mean08_060_a4 : check data08 dataPacked08 60 (Count.a4 60) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_060_a3 : check data08 dataPacked08 60 (Count.a3 60) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_060_a2 : check data08 dataPacked08 60 (Count.a2 60) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_060_a1 : check data08 dataPacked08 60 (Count.a1 60) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_060 : core data08 dataPacked08 60 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_060_a4 ?_
  refine accept mean08_060_a3 ?_
  refine accept mean08_060_a2 ?_
  refine accept mean08_060_a1 ?_
  simp

private theorem mean08_061_a4 : check data08 dataPacked08 61 (Count.a4 61) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_061_a3 : check data08 dataPacked08 61 (Count.a3 61) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_061_a2 : check data08 dataPacked08 61 (Count.a2 61) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_061_a1 : check data08 dataPacked08 61 (Count.a1 61) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_061 : core data08 dataPacked08 61 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_061_a4 ?_
  refine accept mean08_061_a3 ?_
  refine accept mean08_061_a2 ?_
  refine accept mean08_061_a1 ?_
  simp

private theorem mean08_062_a4 : check data08 dataPacked08 62 (Count.a4 62) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_062_a3 : check data08 dataPacked08 62 (Count.a3 62) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_062_a2 : check data08 dataPacked08 62 (Count.a2 62) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_062_a1 : check data08 dataPacked08 62 (Count.a1 62) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_062 : core data08 dataPacked08 62 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_062_a4 ?_
  refine accept mean08_062_a3 ?_
  refine accept mean08_062_a2 ?_
  refine accept mean08_062_a1 ?_
  simp

private theorem mean08_063_a4 : check data08 dataPacked08 63 (Count.a4 63) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_063_a3 : check data08 dataPacked08 63 (Count.a3 63) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_063_a2 : check data08 dataPacked08 63 (Count.a2 63) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_063_a1 : check data08 dataPacked08 63 (Count.a1 63) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_063 : core data08 dataPacked08 63 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_063_a4 ?_
  refine accept mean08_063_a3 ?_
  refine accept mean08_063_a2 ?_
  refine accept mean08_063_a1 ?_
  simp

theorem spanE08V056 : Segment data08 dataPacked08 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean08_056)
  (single mean08_057))
  (join 58 1 1
  (single mean08_058)
  (single mean08_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean08_060)
  (single mean08_061))
  (join 62 1 1
  (single mean08_062)
  (single mean08_063))))

end Reservations.Exterior.CertKernel.Ultra
