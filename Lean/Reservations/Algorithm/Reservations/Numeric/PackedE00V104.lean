import Reservations.CloudPackedCoverage
import Reservations.UltraData00

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_104_a4 :
    check data00 dataPacked00 104 (Count.a4 104) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_104_a3 :
    check data00 dataPacked00 104 (Count.a3 104) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_104_a2 :
    check data00 dataPacked00 104 (Count.a2 104) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_104_b4 :
    check data00 dataPacked00 104 (Count.b4 104) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_104_b3 :
    check data00 dataPacked00 104 (Count.b3 104) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_104_b2 :
    check data00 dataPacked00 104 (Count.b2 104) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_104 : Retained data00 dataPacked00 false 104 := by
  refine accept mean00_104_a4 ?_
  refine accept mean00_104_a3 ?_
  refine accept mean00_104_a2 ?_
  refine accept mean00_104_b4 ?_
  refine accept mean00_104_b3 ?_
  refine accept mean00_104_b2 ?_
  simp

private theorem mean00_105_a4 :
    check data00 dataPacked00 105 (Count.a4 105) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_105_a3 :
    check data00 dataPacked00 105 (Count.a3 105) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_105_a2 :
    check data00 dataPacked00 105 (Count.a2 105) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_105_b4 :
    check data00 dataPacked00 105 (Count.b4 105) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_105_b3 :
    check data00 dataPacked00 105 (Count.b3 105) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_105_b2 :
    check data00 dataPacked00 105 (Count.b2 105) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_105 : Retained data00 dataPacked00 false 105 := by
  refine accept mean00_105_a4 ?_
  refine accept mean00_105_a3 ?_
  refine accept mean00_105_a2 ?_
  refine accept mean00_105_b4 ?_
  refine accept mean00_105_b3 ?_
  refine accept mean00_105_b2 ?_
  simp

private theorem mean00_106_a4 :
    check data00 dataPacked00 106 (Count.a4 106) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_106_a3 :
    check data00 dataPacked00 106 (Count.a3 106) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_106_a2 :
    check data00 dataPacked00 106 (Count.a2 106) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_106_b4 :
    check data00 dataPacked00 106 (Count.b4 106) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_106_b3 :
    check data00 dataPacked00 106 (Count.b3 106) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_106_b2 :
    check data00 dataPacked00 106 (Count.b2 106) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_106 : Retained data00 dataPacked00 false 106 := by
  refine accept mean00_106_a4 ?_
  refine accept mean00_106_a3 ?_
  refine accept mean00_106_a2 ?_
  refine accept mean00_106_b4 ?_
  refine accept mean00_106_b3 ?_
  refine accept mean00_106_b2 ?_
  simp

private theorem mean00_107_a4 :
    check data00 dataPacked00 107 (Count.a4 107) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_107_a3 :
    check data00 dataPacked00 107 (Count.a3 107) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_107_a2 :
    check data00 dataPacked00 107 (Count.a2 107) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_107_b4 :
    check data00 dataPacked00 107 (Count.b4 107) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_107_b3 :
    check data00 dataPacked00 107 (Count.b3 107) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_107_b2 :
    check data00 dataPacked00 107 (Count.b2 107) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_107 : Retained data00 dataPacked00 false 107 := by
  refine accept mean00_107_a4 ?_
  refine accept mean00_107_a3 ?_
  refine accept mean00_107_a2 ?_
  refine accept mean00_107_b4 ?_
  refine accept mean00_107_b3 ?_
  refine accept mean00_107_b2 ?_
  simp

private theorem mean00_108_a4 :
    check data00 dataPacked00 108 (Count.a4 108) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_108_a3 :
    check data00 dataPacked00 108 (Count.a3 108) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_108_a2 :
    check data00 dataPacked00 108 (Count.a2 108) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_108_b4 :
    check data00 dataPacked00 108 (Count.b4 108) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_108_b3 :
    check data00 dataPacked00 108 (Count.b3 108) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_108_b2 :
    check data00 dataPacked00 108 (Count.b2 108) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_108 : Retained data00 dataPacked00 false 108 := by
  refine accept mean00_108_a4 ?_
  refine accept mean00_108_a3 ?_
  refine accept mean00_108_a2 ?_
  refine accept mean00_108_b4 ?_
  refine accept mean00_108_b3 ?_
  refine accept mean00_108_b2 ?_
  simp

private theorem mean00_109_a4 :
    check data00 dataPacked00 109 (Count.a4 109) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_109_a3 :
    check data00 dataPacked00 109 (Count.a3 109) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_109_a2 :
    check data00 dataPacked00 109 (Count.a2 109) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_109_b4 :
    check data00 dataPacked00 109 (Count.b4 109) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_109_b3 :
    check data00 dataPacked00 109 (Count.b3 109) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_109_b2 :
    check data00 dataPacked00 109 (Count.b2 109) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_109 : Retained data00 dataPacked00 false 109 := by
  refine accept mean00_109_a4 ?_
  refine accept mean00_109_a3 ?_
  refine accept mean00_109_a2 ?_
  refine accept mean00_109_b4 ?_
  refine accept mean00_109_b3 ?_
  refine accept mean00_109_b2 ?_
  simp

private theorem mean00_110_a4 :
    check data00 dataPacked00 110 (Count.a4 110) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_110_a3 :
    check data00 dataPacked00 110 (Count.a3 110) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_110_a2 :
    check data00 dataPacked00 110 (Count.a2 110) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_110_b4 :
    check data00 dataPacked00 110 (Count.b4 110) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_110_b3 :
    check data00 dataPacked00 110 (Count.b3 110) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_110_b2 :
    check data00 dataPacked00 110 (Count.b2 110) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_110 : Retained data00 dataPacked00 false 110 := by
  refine accept mean00_110_a4 ?_
  refine accept mean00_110_a3 ?_
  refine accept mean00_110_a2 ?_
  refine accept mean00_110_b4 ?_
  refine accept mean00_110_b3 ?_
  refine accept mean00_110_b2 ?_
  simp

private theorem mean00_111_a4 :
    check data00 dataPacked00 111 (Count.a4 111) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_111_a3 :
    check data00 dataPacked00 111 (Count.a3 111) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_111_a2 :
    check data00 dataPacked00 111 (Count.a2 111) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_111_b4 :
    check data00 dataPacked00 111 (Count.b4 111) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_111_b3 :
    check data00 dataPacked00 111 (Count.b3 111) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean00_111_b2 :
    check data00 dataPacked00 111 (Count.b2 111) = true :=
  fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean00_111 : Retained data00 dataPacked00 false 111 := by
  refine accept mean00_111_a4 ?_
  refine accept mean00_111_a3 ?_
  refine accept mean00_111_a2 ?_
  refine accept mean00_111_b4 ?_
  refine accept mean00_111_b3 ?_
  refine accept mean00_111_b2 ?_
  simp

theorem coveredE00V104 : RetainedSegment data00 dataPacked00 false 104 8 :=
  (RetainedSegment.join 104 4 4
    (RetainedSegment.join 104 2 2
    (RetainedSegment.join 104 1 1
    (RetainedSegment.single mean00_104)
    (RetainedSegment.single mean00_105))
    (RetainedSegment.join 106 1 1
    (RetainedSegment.single mean00_106)
    (RetainedSegment.single mean00_107)))
    (RetainedSegment.join 108 2 2
    (RetainedSegment.join 108 1 1
    (RetainedSegment.single mean00_108)
    (RetainedSegment.single mean00_109))
    (RetainedSegment.join 110 1 1
    (RetainedSegment.single mean00_110)
    (RetainedSegment.single mean00_111))))

theorem spanE00V104 : Segment data00 dataPacked00 104 8 :=
  coveredE00V104.segment

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00V104
