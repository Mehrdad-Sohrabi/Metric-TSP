import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData09

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean09_160_a4 : check data09 dataPacked09 160 (Count.a4 160) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_160_a3 : check data09 dataPacked09 160 (Count.a3 160) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_160_a2 : check data09 dataPacked09 160 (Count.a2 160) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_160_b4 : check data09 dataPacked09 160 (Count.b4 160) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_160_b3 : check data09 dataPacked09 160 (Count.b3 160) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_160_b2 : check data09 dataPacked09 160 (Count.b2 160) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_160 : core data09 dataPacked09 160 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_160_a4 ?_
  refine accept mean09_160_a3 ?_
  refine accept mean09_160_a2 ?_
  refine accept mean09_160_b4 ?_
  refine accept mean09_160_b3 ?_
  refine accept mean09_160_b2 ?_
  simp

private theorem mean09_161_a4 : check data09 dataPacked09 161 (Count.a4 161) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_161_a3 : check data09 dataPacked09 161 (Count.a3 161) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_161_a2 : check data09 dataPacked09 161 (Count.a2 161) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_161_b4 : check data09 dataPacked09 161 (Count.b4 161) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_161_b3 : check data09 dataPacked09 161 (Count.b3 161) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_161_b2 : check data09 dataPacked09 161 (Count.b2 161) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_161 : core data09 dataPacked09 161 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_161_a4 ?_
  refine accept mean09_161_a3 ?_
  refine accept mean09_161_a2 ?_
  refine accept mean09_161_b4 ?_
  refine accept mean09_161_b3 ?_
  refine accept mean09_161_b2 ?_
  simp

private theorem mean09_162_a4 : check data09 dataPacked09 162 (Count.a4 162) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_162_a3 : check data09 dataPacked09 162 (Count.a3 162) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_162_a2 : check data09 dataPacked09 162 (Count.a2 162) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_162_b4 : check data09 dataPacked09 162 (Count.b4 162) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_162_b3 : check data09 dataPacked09 162 (Count.b3 162) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_162_b2 : check data09 dataPacked09 162 (Count.b2 162) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_162 : core data09 dataPacked09 162 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_162_a4 ?_
  refine accept mean09_162_a3 ?_
  refine accept mean09_162_a2 ?_
  refine accept mean09_162_b4 ?_
  refine accept mean09_162_b3 ?_
  refine accept mean09_162_b2 ?_
  simp

private theorem mean09_163_a4 : check data09 dataPacked09 163 (Count.a4 163) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_163_a3 : check data09 dataPacked09 163 (Count.a3 163) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_163_a2 : check data09 dataPacked09 163 (Count.a2 163) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_163_b4 : check data09 dataPacked09 163 (Count.b4 163) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_163_b3 : check data09 dataPacked09 163 (Count.b3 163) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_163_b2 : check data09 dataPacked09 163 (Count.b2 163) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_163 : core data09 dataPacked09 163 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_163_a4 ?_
  refine accept mean09_163_a3 ?_
  refine accept mean09_163_a2 ?_
  refine accept mean09_163_b4 ?_
  refine accept mean09_163_b3 ?_
  refine accept mean09_163_b2 ?_
  simp

private theorem mean09_164_a4 : check data09 dataPacked09 164 (Count.a4 164) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_164_a3 : check data09 dataPacked09 164 (Count.a3 164) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_164_a2 : check data09 dataPacked09 164 (Count.a2 164) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_164_b4 : check data09 dataPacked09 164 (Count.b4 164) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_164_b3 : check data09 dataPacked09 164 (Count.b3 164) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_164_b2 : check data09 dataPacked09 164 (Count.b2 164) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_164 : core data09 dataPacked09 164 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_164_a4 ?_
  refine accept mean09_164_a3 ?_
  refine accept mean09_164_a2 ?_
  refine accept mean09_164_b4 ?_
  refine accept mean09_164_b3 ?_
  refine accept mean09_164_b2 ?_
  simp

private theorem mean09_165_a4 : check data09 dataPacked09 165 (Count.a4 165) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_165_a3 : check data09 dataPacked09 165 (Count.a3 165) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_165_a2 : check data09 dataPacked09 165 (Count.a2 165) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_165_b4 : check data09 dataPacked09 165 (Count.b4 165) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_165_b3 : check data09 dataPacked09 165 (Count.b3 165) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_165_b2 : check data09 dataPacked09 165 (Count.b2 165) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_165 : core data09 dataPacked09 165 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_165_a4 ?_
  refine accept mean09_165_a3 ?_
  refine accept mean09_165_a2 ?_
  refine accept mean09_165_b4 ?_
  refine accept mean09_165_b3 ?_
  refine accept mean09_165_b2 ?_
  simp

private theorem mean09_166_a4 : check data09 dataPacked09 166 (Count.a4 166) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_166_a3 : check data09 dataPacked09 166 (Count.a3 166) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_166_a2 : check data09 dataPacked09 166 (Count.a2 166) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_166_b4 : check data09 dataPacked09 166 (Count.b4 166) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_166_b3 : check data09 dataPacked09 166 (Count.b3 166) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_166_b2 : check data09 dataPacked09 166 (Count.b2 166) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_166 : core data09 dataPacked09 166 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_166_a4 ?_
  refine accept mean09_166_a3 ?_
  refine accept mean09_166_a2 ?_
  refine accept mean09_166_b4 ?_
  refine accept mean09_166_b3 ?_
  refine accept mean09_166_b2 ?_
  simp

private theorem mean09_167_a4 : check data09 dataPacked09 167 (Count.a4 167) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_167_a3 : check data09 dataPacked09 167 (Count.a3 167) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_167_a2 : check data09 dataPacked09 167 (Count.a2 167) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_167_b4 : check data09 dataPacked09 167 (Count.b4 167) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_167_b3 : check data09 dataPacked09 167 (Count.b3 167) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean09_167_b2 : check data09 dataPacked09 167 (Count.b2 167) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean09_167 : core data09 dataPacked09 167 = true := by
  apply List.all_eq_true.mpr
  refine accept mean09_167_a4 ?_
  refine accept mean09_167_a3 ?_
  refine accept mean09_167_a2 ?_
  refine accept mean09_167_b4 ?_
  refine accept mean09_167_b3 ?_
  refine accept mean09_167_b2 ?_
  simp

theorem spanE09V160 : Segment data09 dataPacked09 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean09_160)
  (single mean09_161))
  (join 162 1 1
  (single mean09_162)
  (single mean09_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean09_164)
  (single mean09_165))
  (join 166 1 1
  (single mean09_166)
  (single mean09_167))))

end Reservations.Exterior.CertKernel.Ultra
