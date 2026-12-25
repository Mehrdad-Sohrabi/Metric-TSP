import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData12

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean12_088_a4 : check data12 dataPacked12 88 (Count.a4 88) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_088_a3 : check data12 dataPacked12 88 (Count.a3 88) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_088_a2 : check data12 dataPacked12 88 (Count.a2 88) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_088_a1 : check data12 dataPacked12 88 (Count.a1 88) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_088 : core data12 dataPacked12 88 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_088_a4 ?_
  refine accept mean12_088_a3 ?_
  refine accept mean12_088_a2 ?_
  refine accept mean12_088_a1 ?_
  simp

private theorem mean12_089_a4 : check data12 dataPacked12 89 (Count.a4 89) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_089_a3 : check data12 dataPacked12 89 (Count.a3 89) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_089_a2 : check data12 dataPacked12 89 (Count.a2 89) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_089_a1 : check data12 dataPacked12 89 (Count.a1 89) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_089 : core data12 dataPacked12 89 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_089_a4 ?_
  refine accept mean12_089_a3 ?_
  refine accept mean12_089_a2 ?_
  refine accept mean12_089_a1 ?_
  simp

private theorem mean12_090_a4 : check data12 dataPacked12 90 (Count.a4 90) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_090_a3 : check data12 dataPacked12 90 (Count.a3 90) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_090_a2 : check data12 dataPacked12 90 (Count.a2 90) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_090_a1 : check data12 dataPacked12 90 (Count.a1 90) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_090 : core data12 dataPacked12 90 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_090_a4 ?_
  refine accept mean12_090_a3 ?_
  refine accept mean12_090_a2 ?_
  refine accept mean12_090_a1 ?_
  simp

private theorem mean12_091_a4 : check data12 dataPacked12 91 (Count.a4 91) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_091_a3 : check data12 dataPacked12 91 (Count.a3 91) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_091_a2 : check data12 dataPacked12 91 (Count.a2 91) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_091_a1 : check data12 dataPacked12 91 (Count.a1 91) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_091 : core data12 dataPacked12 91 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_091_a4 ?_
  refine accept mean12_091_a3 ?_
  refine accept mean12_091_a2 ?_
  refine accept mean12_091_a1 ?_
  simp

private theorem mean12_092_a4 : check data12 dataPacked12 92 (Count.a4 92) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_092_a3 : check data12 dataPacked12 92 (Count.a3 92) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_092_a2 : check data12 dataPacked12 92 (Count.a2 92) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_092_a1 : check data12 dataPacked12 92 (Count.a1 92) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_092 : core data12 dataPacked12 92 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_092_a4 ?_
  refine accept mean12_092_a3 ?_
  refine accept mean12_092_a2 ?_
  refine accept mean12_092_a1 ?_
  simp

private theorem mean12_093_a4 : check data12 dataPacked12 93 (Count.a4 93) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_093_a3 : check data12 dataPacked12 93 (Count.a3 93) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_093_a2 : check data12 dataPacked12 93 (Count.a2 93) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_093_a1 : check data12 dataPacked12 93 (Count.a1 93) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_093 : core data12 dataPacked12 93 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_093_a4 ?_
  refine accept mean12_093_a3 ?_
  refine accept mean12_093_a2 ?_
  refine accept mean12_093_a1 ?_
  simp

private theorem mean12_094_a4 : check data12 dataPacked12 94 (Count.a4 94) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_094_a3 : check data12 dataPacked12 94 (Count.a3 94) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_094_a2 : check data12 dataPacked12 94 (Count.a2 94) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_094_a1 : check data12 dataPacked12 94 (Count.a1 94) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_094 : core data12 dataPacked12 94 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_094_a4 ?_
  refine accept mean12_094_a3 ?_
  refine accept mean12_094_a2 ?_
  refine accept mean12_094_a1 ?_
  simp

private theorem mean12_095_a4 : check data12 dataPacked12 95 (Count.a4 95) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_095_a3 : check data12 dataPacked12 95 (Count.a3 95) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_095_a2 : check data12 dataPacked12 95 (Count.a2 95) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean12_095_a1 : check data12 dataPacked12 95 (Count.a1 95) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean12_095 : core data12 dataPacked12 95 = true := by
  apply List.all_eq_true.mpr
  refine accept mean12_095_a4 ?_
  refine accept mean12_095_a3 ?_
  refine accept mean12_095_a2 ?_
  refine accept mean12_095_a1 ?_
  simp

theorem spanE12V088 : Segment data12 dataPacked12 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean12_088)
  (single mean12_089))
  (join 90 1 1
  (single mean12_090)
  (single mean12_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean12_092)
  (single mean12_093))
  (join 94 1 1
  (single mean12_094)
  (single mean12_095))))

end Reservations.Exterior.CertKernel.Ultra
