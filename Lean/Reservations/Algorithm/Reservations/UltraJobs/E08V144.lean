import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData08

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean08_144_a4 : check data08 dataPacked08 144 (Count.a4 144) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_144_a3 : check data08 dataPacked08 144 (Count.a3 144) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_144_a2 : check data08 dataPacked08 144 (Count.a2 144) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_144_b4 : check data08 dataPacked08 144 (Count.b4 144) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_144_b3 : check data08 dataPacked08 144 (Count.b3 144) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_144_b2 : check data08 dataPacked08 144 (Count.b2 144) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_144 : core data08 dataPacked08 144 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_144_a4 ?_
  refine accept mean08_144_a3 ?_
  refine accept mean08_144_a2 ?_
  refine accept mean08_144_b4 ?_
  refine accept mean08_144_b3 ?_
  refine accept mean08_144_b2 ?_
  simp

private theorem mean08_145_a4 : check data08 dataPacked08 145 (Count.a4 145) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_145_a3 : check data08 dataPacked08 145 (Count.a3 145) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_145_a2 : check data08 dataPacked08 145 (Count.a2 145) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_145_b4 : check data08 dataPacked08 145 (Count.b4 145) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_145_b3 : check data08 dataPacked08 145 (Count.b3 145) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_145_b2 : check data08 dataPacked08 145 (Count.b2 145) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_145 : core data08 dataPacked08 145 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_145_a4 ?_
  refine accept mean08_145_a3 ?_
  refine accept mean08_145_a2 ?_
  refine accept mean08_145_b4 ?_
  refine accept mean08_145_b3 ?_
  refine accept mean08_145_b2 ?_
  simp

private theorem mean08_146_a4 : check data08 dataPacked08 146 (Count.a4 146) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_146_a3 : check data08 dataPacked08 146 (Count.a3 146) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_146_a2 : check data08 dataPacked08 146 (Count.a2 146) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_146_b4 : check data08 dataPacked08 146 (Count.b4 146) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_146_b3 : check data08 dataPacked08 146 (Count.b3 146) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_146_b2 : check data08 dataPacked08 146 (Count.b2 146) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_146 : core data08 dataPacked08 146 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_146_a4 ?_
  refine accept mean08_146_a3 ?_
  refine accept mean08_146_a2 ?_
  refine accept mean08_146_b4 ?_
  refine accept mean08_146_b3 ?_
  refine accept mean08_146_b2 ?_
  simp

private theorem mean08_147_a4 : check data08 dataPacked08 147 (Count.a4 147) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_147_a3 : check data08 dataPacked08 147 (Count.a3 147) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_147_a2 : check data08 dataPacked08 147 (Count.a2 147) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_147_b4 : check data08 dataPacked08 147 (Count.b4 147) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_147_b3 : check data08 dataPacked08 147 (Count.b3 147) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_147_b2 : check data08 dataPacked08 147 (Count.b2 147) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_147 : core data08 dataPacked08 147 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_147_a4 ?_
  refine accept mean08_147_a3 ?_
  refine accept mean08_147_a2 ?_
  refine accept mean08_147_b4 ?_
  refine accept mean08_147_b3 ?_
  refine accept mean08_147_b2 ?_
  simp

private theorem mean08_148_a4 : check data08 dataPacked08 148 (Count.a4 148) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_148_a3 : check data08 dataPacked08 148 (Count.a3 148) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_148_a2 : check data08 dataPacked08 148 (Count.a2 148) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_148_b4 : check data08 dataPacked08 148 (Count.b4 148) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_148_b3 : check data08 dataPacked08 148 (Count.b3 148) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_148_b2 : check data08 dataPacked08 148 (Count.b2 148) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_148 : core data08 dataPacked08 148 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_148_a4 ?_
  refine accept mean08_148_a3 ?_
  refine accept mean08_148_a2 ?_
  refine accept mean08_148_b4 ?_
  refine accept mean08_148_b3 ?_
  refine accept mean08_148_b2 ?_
  simp

private theorem mean08_149_a4 : check data08 dataPacked08 149 (Count.a4 149) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_149_a3 : check data08 dataPacked08 149 (Count.a3 149) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_149_a2 : check data08 dataPacked08 149 (Count.a2 149) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_149_b4 : check data08 dataPacked08 149 (Count.b4 149) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_149_b3 : check data08 dataPacked08 149 (Count.b3 149) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_149_b2 : check data08 dataPacked08 149 (Count.b2 149) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_149 : core data08 dataPacked08 149 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_149_a4 ?_
  refine accept mean08_149_a3 ?_
  refine accept mean08_149_a2 ?_
  refine accept mean08_149_b4 ?_
  refine accept mean08_149_b3 ?_
  refine accept mean08_149_b2 ?_
  simp

private theorem mean08_150_a4 : check data08 dataPacked08 150 (Count.a4 150) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_150_a3 : check data08 dataPacked08 150 (Count.a3 150) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_150_a2 : check data08 dataPacked08 150 (Count.a2 150) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_150_b4 : check data08 dataPacked08 150 (Count.b4 150) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_150_b3 : check data08 dataPacked08 150 (Count.b3 150) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_150_b2 : check data08 dataPacked08 150 (Count.b2 150) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_150 : core data08 dataPacked08 150 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_150_a4 ?_
  refine accept mean08_150_a3 ?_
  refine accept mean08_150_a2 ?_
  refine accept mean08_150_b4 ?_
  refine accept mean08_150_b3 ?_
  refine accept mean08_150_b2 ?_
  simp

private theorem mean08_151_a4 : check data08 dataPacked08 151 (Count.a4 151) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_151_a3 : check data08 dataPacked08 151 (Count.a3 151) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_151_a2 : check data08 dataPacked08 151 (Count.a2 151) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_151_b4 : check data08 dataPacked08 151 (Count.b4 151) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_151_b3 : check data08 dataPacked08 151 (Count.b3 151) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean08_151_b2 : check data08 dataPacked08 151 (Count.b2 151) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean08_151 : core data08 dataPacked08 151 = true := by
  apply List.all_eq_true.mpr
  refine accept mean08_151_a4 ?_
  refine accept mean08_151_a3 ?_
  refine accept mean08_151_a2 ?_
  refine accept mean08_151_b4 ?_
  refine accept mean08_151_b3 ?_
  refine accept mean08_151_b2 ?_
  simp

theorem spanE08V144 : Segment data08 dataPacked08 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean08_144)
  (single mean08_145))
  (join 146 1 1
  (single mean08_146)
  (single mean08_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean08_148)
  (single mean08_149))
  (join 150 1 1
  (single mean08_150)
  (single mean08_151))))

end Reservations.Exterior.CertKernel.Ultra
