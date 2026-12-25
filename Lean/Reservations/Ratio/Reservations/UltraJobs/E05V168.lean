import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData05

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean05_168_a4 : check data05 dataPacked05 168 (Count.a4 168) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_168_a3 : check data05 dataPacked05 168 (Count.a3 168) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_168_a2 : check data05 dataPacked05 168 (Count.a2 168) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_168_b4 : check data05 dataPacked05 168 (Count.b4 168) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_168_b3 : check data05 dataPacked05 168 (Count.b3 168) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_168_b2 : check data05 dataPacked05 168 (Count.b2 168) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_168 : core data05 dataPacked05 168 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_168_a4 ?_
  refine accept mean05_168_a3 ?_
  refine accept mean05_168_a2 ?_
  refine accept mean05_168_b4 ?_
  refine accept mean05_168_b3 ?_
  refine accept mean05_168_b2 ?_
  simp

private theorem mean05_169_a4 : check data05 dataPacked05 169 (Count.a4 169) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_169_a3 : check data05 dataPacked05 169 (Count.a3 169) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_169_a2 : check data05 dataPacked05 169 (Count.a2 169) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_169_b4 : check data05 dataPacked05 169 (Count.b4 169) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_169_b3 : check data05 dataPacked05 169 (Count.b3 169) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_169_b2 : check data05 dataPacked05 169 (Count.b2 169) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_169 : core data05 dataPacked05 169 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_169_a4 ?_
  refine accept mean05_169_a3 ?_
  refine accept mean05_169_a2 ?_
  refine accept mean05_169_b4 ?_
  refine accept mean05_169_b3 ?_
  refine accept mean05_169_b2 ?_
  simp

private theorem mean05_170_a4 : check data05 dataPacked05 170 (Count.a4 170) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_170_a3 : check data05 dataPacked05 170 (Count.a3 170) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_170_a2 : check data05 dataPacked05 170 (Count.a2 170) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_170_b4 : check data05 dataPacked05 170 (Count.b4 170) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_170_b3 : check data05 dataPacked05 170 (Count.b3 170) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_170_b2 : check data05 dataPacked05 170 (Count.b2 170) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_170 : core data05 dataPacked05 170 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_170_a4 ?_
  refine accept mean05_170_a3 ?_
  refine accept mean05_170_a2 ?_
  refine accept mean05_170_b4 ?_
  refine accept mean05_170_b3 ?_
  refine accept mean05_170_b2 ?_
  simp

private theorem mean05_171_a4 : check data05 dataPacked05 171 (Count.a4 171) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_171_a3 : check data05 dataPacked05 171 (Count.a3 171) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_171_a2 : check data05 dataPacked05 171 (Count.a2 171) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_171_b4 : check data05 dataPacked05 171 (Count.b4 171) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_171_b3 : check data05 dataPacked05 171 (Count.b3 171) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_171_b2 : check data05 dataPacked05 171 (Count.b2 171) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_171 : core data05 dataPacked05 171 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_171_a4 ?_
  refine accept mean05_171_a3 ?_
  refine accept mean05_171_a2 ?_
  refine accept mean05_171_b4 ?_
  refine accept mean05_171_b3 ?_
  refine accept mean05_171_b2 ?_
  simp

private theorem mean05_172_a4 : check data05 dataPacked05 172 (Count.a4 172) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_172_a3 : check data05 dataPacked05 172 (Count.a3 172) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_172_a2 : check data05 dataPacked05 172 (Count.a2 172) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_172_b4 : check data05 dataPacked05 172 (Count.b4 172) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_172_b3 : check data05 dataPacked05 172 (Count.b3 172) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_172_b2 : check data05 dataPacked05 172 (Count.b2 172) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_172 : core data05 dataPacked05 172 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_172_a4 ?_
  refine accept mean05_172_a3 ?_
  refine accept mean05_172_a2 ?_
  refine accept mean05_172_b4 ?_
  refine accept mean05_172_b3 ?_
  refine accept mean05_172_b2 ?_
  simp

private theorem mean05_173_a4 : check data05 dataPacked05 173 (Count.a4 173) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_173_a3 : check data05 dataPacked05 173 (Count.a3 173) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_173_a2 : check data05 dataPacked05 173 (Count.a2 173) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_173_b4 : check data05 dataPacked05 173 (Count.b4 173) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_173_b3 : check data05 dataPacked05 173 (Count.b3 173) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_173_b2 : check data05 dataPacked05 173 (Count.b2 173) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_173 : core data05 dataPacked05 173 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_173_a4 ?_
  refine accept mean05_173_a3 ?_
  refine accept mean05_173_a2 ?_
  refine accept mean05_173_b4 ?_
  refine accept mean05_173_b3 ?_
  refine accept mean05_173_b2 ?_
  simp

private theorem mean05_174_a4 : check data05 dataPacked05 174 (Count.a4 174) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_174_a3 : check data05 dataPacked05 174 (Count.a3 174) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_174_a2 : check data05 dataPacked05 174 (Count.a2 174) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_174_b4 : check data05 dataPacked05 174 (Count.b4 174) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_174_b3 : check data05 dataPacked05 174 (Count.b3 174) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_174_b2 : check data05 dataPacked05 174 (Count.b2 174) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_174 : core data05 dataPacked05 174 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_174_a4 ?_
  refine accept mean05_174_a3 ?_
  refine accept mean05_174_a2 ?_
  refine accept mean05_174_b4 ?_
  refine accept mean05_174_b3 ?_
  refine accept mean05_174_b2 ?_
  simp

private theorem mean05_175_a4 : check data05 dataPacked05 175 (Count.a4 175) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_175_a3 : check data05 dataPacked05 175 (Count.a3 175) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_175_a2 : check data05 dataPacked05 175 (Count.a2 175) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_175_b4 : check data05 dataPacked05 175 (Count.b4 175) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_175_b3 : check data05 dataPacked05 175 (Count.b3 175) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_175_b2 : check data05 dataPacked05 175 (Count.b2 175) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_175 : core data05 dataPacked05 175 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_175_a4 ?_
  refine accept mean05_175_a3 ?_
  refine accept mean05_175_a2 ?_
  refine accept mean05_175_b4 ?_
  refine accept mean05_175_b3 ?_
  refine accept mean05_175_b2 ?_
  simp

theorem spanE05V168 : Segment data05 dataPacked05 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean05_168)
  (single mean05_169))
  (join 170 1 1
  (single mean05_170)
  (single mean05_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean05_172)
  (single mean05_173))
  (join 174 1 1
  (single mean05_174)
  (single mean05_175))))

end Reservations.Exterior.CertKernel.Ultra
