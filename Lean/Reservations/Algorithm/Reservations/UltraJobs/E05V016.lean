import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData05

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean05_016_a4 : check data05 dataPacked05 16 (Count.a4 16) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_016_a3 : check data05 dataPacked05 16 (Count.a3 16) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_016_a2 : check data05 dataPacked05 16 (Count.a2 16) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_016_a1 : check data05 dataPacked05 16 (Count.a1 16) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_016 : core data05 dataPacked05 16 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_016_a4 ?_
  refine accept mean05_016_a3 ?_
  refine accept mean05_016_a2 ?_
  refine accept mean05_016_a1 ?_
  simp

private theorem mean05_017_a4 : check data05 dataPacked05 17 (Count.a4 17) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_017_a3 : check data05 dataPacked05 17 (Count.a3 17) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_017_a2 : check data05 dataPacked05 17 (Count.a2 17) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_017_a1 : check data05 dataPacked05 17 (Count.a1 17) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_017 : core data05 dataPacked05 17 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_017_a4 ?_
  refine accept mean05_017_a3 ?_
  refine accept mean05_017_a2 ?_
  refine accept mean05_017_a1 ?_
  simp

private theorem mean05_018_a4 : check data05 dataPacked05 18 (Count.a4 18) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_018_a3 : check data05 dataPacked05 18 (Count.a3 18) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_018_a2 : check data05 dataPacked05 18 (Count.a2 18) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_018_a1 : check data05 dataPacked05 18 (Count.a1 18) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_018 : core data05 dataPacked05 18 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_018_a4 ?_
  refine accept mean05_018_a3 ?_
  refine accept mean05_018_a2 ?_
  refine accept mean05_018_a1 ?_
  simp

private theorem mean05_019_a4 : check data05 dataPacked05 19 (Count.a4 19) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_019_a3 : check data05 dataPacked05 19 (Count.a3 19) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_019_a2 : check data05 dataPacked05 19 (Count.a2 19) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_019_a1 : check data05 dataPacked05 19 (Count.a1 19) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_019 : core data05 dataPacked05 19 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_019_a4 ?_
  refine accept mean05_019_a3 ?_
  refine accept mean05_019_a2 ?_
  refine accept mean05_019_a1 ?_
  simp

private theorem mean05_020_a4 : check data05 dataPacked05 20 (Count.a4 20) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_020_a3 : check data05 dataPacked05 20 (Count.a3 20) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_020_a2 : check data05 dataPacked05 20 (Count.a2 20) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_020_a1 : check data05 dataPacked05 20 (Count.a1 20) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_020 : core data05 dataPacked05 20 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_020_a4 ?_
  refine accept mean05_020_a3 ?_
  refine accept mean05_020_a2 ?_
  refine accept mean05_020_a1 ?_
  simp

private theorem mean05_021_a4 : check data05 dataPacked05 21 (Count.a4 21) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_021_a3 : check data05 dataPacked05 21 (Count.a3 21) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_021_a2 : check data05 dataPacked05 21 (Count.a2 21) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_021_a1 : check data05 dataPacked05 21 (Count.a1 21) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_021 : core data05 dataPacked05 21 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_021_a4 ?_
  refine accept mean05_021_a3 ?_
  refine accept mean05_021_a2 ?_
  refine accept mean05_021_a1 ?_
  simp

private theorem mean05_022_a4 : check data05 dataPacked05 22 (Count.a4 22) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_022_a3 : check data05 dataPacked05 22 (Count.a3 22) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_022_a2 : check data05 dataPacked05 22 (Count.a2 22) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_022_a1 : check data05 dataPacked05 22 (Count.a1 22) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_022 : core data05 dataPacked05 22 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_022_a4 ?_
  refine accept mean05_022_a3 ?_
  refine accept mean05_022_a2 ?_
  refine accept mean05_022_a1 ?_
  simp

private theorem mean05_023_a4 : check data05 dataPacked05 23 (Count.a4 23) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_023_a3 : check data05 dataPacked05 23 (Count.a3 23) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_023_a2 : check data05 dataPacked05 23 (Count.a2 23) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_023_a1 : check data05 dataPacked05 23 (Count.a1 23) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_023 : core data05 dataPacked05 23 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_023_a4 ?_
  refine accept mean05_023_a3 ?_
  refine accept mean05_023_a2 ?_
  refine accept mean05_023_a1 ?_
  simp

theorem spanE05V016 : Segment data05 dataPacked05 16 8 :=
  (join 16 4 4
  (join 16 2 2
  (join 16 1 1
  (single mean05_016)
  (single mean05_017))
  (join 18 1 1
  (single mean05_018)
  (single mean05_019)))
  (join 20 2 2
  (join 20 1 1
  (single mean05_020)
  (single mean05_021))
  (join 22 1 1
  (single mean05_022)
  (single mean05_023))))

end Reservations.Exterior.CertKernel.Ultra
