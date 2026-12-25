import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData06

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean06_176_a4 : check data06 dataPacked06 176 (Count.a4 176) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_176_a3 : check data06 dataPacked06 176 (Count.a3 176) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_176_a2 : check data06 dataPacked06 176 (Count.a2 176) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_176_b4 : check data06 dataPacked06 176 (Count.b4 176) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_176_b3 : check data06 dataPacked06 176 (Count.b3 176) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_176_b2 : check data06 dataPacked06 176 (Count.b2 176) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_176 : core data06 dataPacked06 176 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_176_a4 ?_
  refine accept mean06_176_a3 ?_
  refine accept mean06_176_a2 ?_
  refine accept mean06_176_b4 ?_
  refine accept mean06_176_b3 ?_
  refine accept mean06_176_b2 ?_
  simp

private theorem mean06_177_a4 : check data06 dataPacked06 177 (Count.a4 177) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_177_a3 : check data06 dataPacked06 177 (Count.a3 177) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_177_a2 : check data06 dataPacked06 177 (Count.a2 177) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_177_b4 : check data06 dataPacked06 177 (Count.b4 177) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_177_b3 : check data06 dataPacked06 177 (Count.b3 177) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_177_b2 : check data06 dataPacked06 177 (Count.b2 177) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_177 : core data06 dataPacked06 177 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_177_a4 ?_
  refine accept mean06_177_a3 ?_
  refine accept mean06_177_a2 ?_
  refine accept mean06_177_b4 ?_
  refine accept mean06_177_b3 ?_
  refine accept mean06_177_b2 ?_
  simp

private theorem mean06_178_a4 : check data06 dataPacked06 178 (Count.a4 178) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_178_a3 : check data06 dataPacked06 178 (Count.a3 178) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_178_a2 : check data06 dataPacked06 178 (Count.a2 178) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_178_b4 : check data06 dataPacked06 178 (Count.b4 178) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_178_b3 : check data06 dataPacked06 178 (Count.b3 178) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_178_b2 : check data06 dataPacked06 178 (Count.b2 178) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_178 : core data06 dataPacked06 178 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_178_a4 ?_
  refine accept mean06_178_a3 ?_
  refine accept mean06_178_a2 ?_
  refine accept mean06_178_b4 ?_
  refine accept mean06_178_b3 ?_
  refine accept mean06_178_b2 ?_
  simp

private theorem mean06_179_a4 : check data06 dataPacked06 179 (Count.a4 179) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_179_a3 : check data06 dataPacked06 179 (Count.a3 179) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_179_a2 : check data06 dataPacked06 179 (Count.a2 179) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_179_b4 : check data06 dataPacked06 179 (Count.b4 179) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_179_b3 : check data06 dataPacked06 179 (Count.b3 179) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_179_b2 : check data06 dataPacked06 179 (Count.b2 179) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_179 : core data06 dataPacked06 179 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_179_a4 ?_
  refine accept mean06_179_a3 ?_
  refine accept mean06_179_a2 ?_
  refine accept mean06_179_b4 ?_
  refine accept mean06_179_b3 ?_
  refine accept mean06_179_b2 ?_
  simp

private theorem mean06_180_a4 : check data06 dataPacked06 180 (Count.a4 180) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_180_a3 : check data06 dataPacked06 180 (Count.a3 180) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_180_a2 : check data06 dataPacked06 180 (Count.a2 180) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_180_b4 : check data06 dataPacked06 180 (Count.b4 180) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_180_b3 : check data06 dataPacked06 180 (Count.b3 180) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_180_b2 : check data06 dataPacked06 180 (Count.b2 180) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_180 : core data06 dataPacked06 180 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_180_a4 ?_
  refine accept mean06_180_a3 ?_
  refine accept mean06_180_a2 ?_
  refine accept mean06_180_b4 ?_
  refine accept mean06_180_b3 ?_
  refine accept mean06_180_b2 ?_
  simp

private theorem mean06_181_a4 : check data06 dataPacked06 181 (Count.a4 181) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_181_a3 : check data06 dataPacked06 181 (Count.a3 181) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_181_a2 : check data06 dataPacked06 181 (Count.a2 181) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_181_b4 : check data06 dataPacked06 181 (Count.b4 181) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_181_b3 : check data06 dataPacked06 181 (Count.b3 181) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_181_b2 : check data06 dataPacked06 181 (Count.b2 181) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_181 : core data06 dataPacked06 181 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_181_a4 ?_
  refine accept mean06_181_a3 ?_
  refine accept mean06_181_a2 ?_
  refine accept mean06_181_b4 ?_
  refine accept mean06_181_b3 ?_
  refine accept mean06_181_b2 ?_
  simp

private theorem mean06_182_a4 : check data06 dataPacked06 182 (Count.a4 182) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_182_a3 : check data06 dataPacked06 182 (Count.a3 182) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_182_a2 : check data06 dataPacked06 182 (Count.a2 182) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_182_b4 : check data06 dataPacked06 182 (Count.b4 182) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_182_b3 : check data06 dataPacked06 182 (Count.b3 182) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_182_b2 : check data06 dataPacked06 182 (Count.b2 182) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_182 : core data06 dataPacked06 182 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_182_a4 ?_
  refine accept mean06_182_a3 ?_
  refine accept mean06_182_a2 ?_
  refine accept mean06_182_b4 ?_
  refine accept mean06_182_b3 ?_
  refine accept mean06_182_b2 ?_
  simp

private theorem mean06_183_a4 : check data06 dataPacked06 183 (Count.a4 183) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_183_a3 : check data06 dataPacked06 183 (Count.a3 183) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_183_a2 : check data06 dataPacked06 183 (Count.a2 183) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_183_b4 : check data06 dataPacked06 183 (Count.b4 183) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_183_b3 : check data06 dataPacked06 183 (Count.b3 183) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean06_183_b2 : check data06 dataPacked06 183 (Count.b2 183) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean06_183 : core data06 dataPacked06 183 = true := by
  apply List.all_eq_true.mpr
  refine accept mean06_183_a4 ?_
  refine accept mean06_183_a3 ?_
  refine accept mean06_183_a2 ?_
  refine accept mean06_183_b4 ?_
  refine accept mean06_183_b3 ?_
  refine accept mean06_183_b2 ?_
  simp

theorem spanE06V176 : Segment data06 dataPacked06 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean06_176)
  (single mean06_177))
  (join 178 1 1
  (single mean06_178)
  (single mean06_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean06_180)
  (single mean06_181))
  (join 182 1 1
  (single mean06_182)
  (single mean06_183))))

end Reservations.Exterior.CertKernel.Ultra
