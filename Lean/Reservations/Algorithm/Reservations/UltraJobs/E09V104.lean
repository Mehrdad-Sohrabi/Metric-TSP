import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData09

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean09_104_a4 : check data09 dataPacked09 104 (Count.a4 104) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_104_a3 : check data09 dataPacked09 104 (Count.a3 104) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_104_a2 : check data09 dataPacked09 104 (Count.a2 104) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_104_b4 : check data09 dataPacked09 104 (Count.b4 104) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_104_b3 : check data09 dataPacked09 104 (Count.b3 104) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_104_b2 : check data09 dataPacked09 104 (Count.b2 104) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_104 : core data09 dataPacked09 104 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_104_a4 ?_
  refine accept mean09_104_a3 ?_
  refine accept mean09_104_a2 ?_
  refine accept mean09_104_b4 ?_
  refine accept mean09_104_b3 ?_
  refine accept mean09_104_b2 ?_
  simp

private theorem mean09_105_a4 : check data09 dataPacked09 105 (Count.a4 105) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_105_a3 : check data09 dataPacked09 105 (Count.a3 105) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_105_a2 : check data09 dataPacked09 105 (Count.a2 105) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_105_b4 : check data09 dataPacked09 105 (Count.b4 105) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_105_b3 : check data09 dataPacked09 105 (Count.b3 105) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_105_b2 : check data09 dataPacked09 105 (Count.b2 105) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_105 : core data09 dataPacked09 105 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_105_a4 ?_
  refine accept mean09_105_a3 ?_
  refine accept mean09_105_a2 ?_
  refine accept mean09_105_b4 ?_
  refine accept mean09_105_b3 ?_
  refine accept mean09_105_b2 ?_
  simp

private theorem mean09_106_a4 : check data09 dataPacked09 106 (Count.a4 106) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_106_a3 : check data09 dataPacked09 106 (Count.a3 106) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_106_a2 : check data09 dataPacked09 106 (Count.a2 106) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_106_b4 : check data09 dataPacked09 106 (Count.b4 106) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_106_b3 : check data09 dataPacked09 106 (Count.b3 106) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_106_b2 : check data09 dataPacked09 106 (Count.b2 106) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_106 : core data09 dataPacked09 106 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_106_a4 ?_
  refine accept mean09_106_a3 ?_
  refine accept mean09_106_a2 ?_
  refine accept mean09_106_b4 ?_
  refine accept mean09_106_b3 ?_
  refine accept mean09_106_b2 ?_
  simp

private theorem mean09_107_a4 : check data09 dataPacked09 107 (Count.a4 107) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_107_a3 : check data09 dataPacked09 107 (Count.a3 107) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_107_a2 : check data09 dataPacked09 107 (Count.a2 107) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_107_b4 : check data09 dataPacked09 107 (Count.b4 107) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_107_b3 : check data09 dataPacked09 107 (Count.b3 107) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_107_b2 : check data09 dataPacked09 107 (Count.b2 107) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_107 : core data09 dataPacked09 107 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_107_a4 ?_
  refine accept mean09_107_a3 ?_
  refine accept mean09_107_a2 ?_
  refine accept mean09_107_b4 ?_
  refine accept mean09_107_b3 ?_
  refine accept mean09_107_b2 ?_
  simp

private theorem mean09_108_a4 : check data09 dataPacked09 108 (Count.a4 108) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_108_a3 : check data09 dataPacked09 108 (Count.a3 108) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_108_a2 : check data09 dataPacked09 108 (Count.a2 108) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_108_b4 : check data09 dataPacked09 108 (Count.b4 108) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_108_b3 : check data09 dataPacked09 108 (Count.b3 108) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_108_b2 : check data09 dataPacked09 108 (Count.b2 108) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_108 : core data09 dataPacked09 108 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_108_a4 ?_
  refine accept mean09_108_a3 ?_
  refine accept mean09_108_a2 ?_
  refine accept mean09_108_b4 ?_
  refine accept mean09_108_b3 ?_
  refine accept mean09_108_b2 ?_
  simp

private theorem mean09_109_a4 : check data09 dataPacked09 109 (Count.a4 109) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_109_a3 : check data09 dataPacked09 109 (Count.a3 109) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_109_a2 : check data09 dataPacked09 109 (Count.a2 109) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_109_b4 : check data09 dataPacked09 109 (Count.b4 109) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_109_b3 : check data09 dataPacked09 109 (Count.b3 109) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_109_b2 : check data09 dataPacked09 109 (Count.b2 109) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_109 : core data09 dataPacked09 109 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_109_a4 ?_
  refine accept mean09_109_a3 ?_
  refine accept mean09_109_a2 ?_
  refine accept mean09_109_b4 ?_
  refine accept mean09_109_b3 ?_
  refine accept mean09_109_b2 ?_
  simp

private theorem mean09_110_a4 : check data09 dataPacked09 110 (Count.a4 110) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_110_a3 : check data09 dataPacked09 110 (Count.a3 110) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_110_a2 : check data09 dataPacked09 110 (Count.a2 110) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_110_b4 : check data09 dataPacked09 110 (Count.b4 110) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_110_b3 : check data09 dataPacked09 110 (Count.b3 110) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_110_b2 : check data09 dataPacked09 110 (Count.b2 110) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_110 : core data09 dataPacked09 110 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_110_a4 ?_
  refine accept mean09_110_a3 ?_
  refine accept mean09_110_a2 ?_
  refine accept mean09_110_b4 ?_
  refine accept mean09_110_b3 ?_
  refine accept mean09_110_b2 ?_
  simp

private theorem mean09_111_a4 : check data09 dataPacked09 111 (Count.a4 111) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_111_a3 : check data09 dataPacked09 111 (Count.a3 111) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_111_a2 : check data09 dataPacked09 111 (Count.a2 111) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_111_b4 : check data09 dataPacked09 111 (Count.b4 111) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_111_b3 : check data09 dataPacked09 111 (Count.b3 111) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_111_b2 : check data09 dataPacked09 111 (Count.b2 111) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_111 : core data09 dataPacked09 111 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_111_a4 ?_
  refine accept mean09_111_a3 ?_
  refine accept mean09_111_a2 ?_
  refine accept mean09_111_b4 ?_
  refine accept mean09_111_b3 ?_
  refine accept mean09_111_b2 ?_
  simp

theorem spanE09V104 : Segment data09 dataPacked09 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean09_104)
  (single mean09_105))
  (join 106 1 1
  (single mean09_106)
  (single mean09_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean09_108)
  (single mean09_109))
  (join 110 1 1
  (single mean09_110)
  (single mean09_111))))

end Reservations.Exterior.CertKernel.Ultra
