import Reservations.CloudPackedCoverage
import Reservations.UltraSegments
import Reservations.UltraData05

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem mean05_184_a4 : check data05 dataPacked05 184 (Count.a4 184) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_184_a3 : check data05 dataPacked05 184 (Count.a3 184) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_184_a2 : check data05 dataPacked05 184 (Count.a2 184) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_184_b4 : check data05 dataPacked05 184 (Count.b4 184) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_184_b3 : check data05 dataPacked05 184 (Count.b3 184) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_184_b2 : check data05 dataPacked05 184 (Count.b2 184) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_184 : core data05 dataPacked05 184 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_184_a4 ?_
  refine accept mean05_184_a3 ?_
  refine accept mean05_184_a2 ?_
  refine accept mean05_184_b4 ?_
  refine accept mean05_184_b3 ?_
  refine accept mean05_184_b2 ?_
  simp

private theorem mean05_185_a4 : check data05 dataPacked05 185 (Count.a4 185) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_185_a3 : check data05 dataPacked05 185 (Count.a3 185) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_185_a2 : check data05 dataPacked05 185 (Count.a2 185) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_185_b4 : check data05 dataPacked05 185 (Count.b4 185) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_185_b3 : check data05 dataPacked05 185 (Count.b3 185) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_185_b2 : check data05 dataPacked05 185 (Count.b2 185) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_185 : core data05 dataPacked05 185 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_185_a4 ?_
  refine accept mean05_185_a3 ?_
  refine accept mean05_185_a2 ?_
  refine accept mean05_185_b4 ?_
  refine accept mean05_185_b3 ?_
  refine accept mean05_185_b2 ?_
  simp

private theorem mean05_186_a4 : check data05 dataPacked05 186 (Count.a4 186) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_186_a3 : check data05 dataPacked05 186 (Count.a3 186) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_186_a2 : check data05 dataPacked05 186 (Count.a2 186) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_186_b4 : check data05 dataPacked05 186 (Count.b4 186) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_186_b3 : check data05 dataPacked05 186 (Count.b3 186) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_186_b2 : check data05 dataPacked05 186 (Count.b2 186) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_186 : core data05 dataPacked05 186 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_186_a4 ?_
  refine accept mean05_186_a3 ?_
  refine accept mean05_186_a2 ?_
  refine accept mean05_186_b4 ?_
  refine accept mean05_186_b3 ?_
  refine accept mean05_186_b2 ?_
  simp

private theorem mean05_187_a4 : check data05 dataPacked05 187 (Count.a4 187) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_187_a3 : check data05 dataPacked05 187 (Count.a3 187) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_187_a2 : check data05 dataPacked05 187 (Count.a2 187) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_187_b4 : check data05 dataPacked05 187 (Count.b4 187) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_187_b3 : check data05 dataPacked05 187 (Count.b3 187) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_187_b2 : check data05 dataPacked05 187 (Count.b2 187) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_187 : core data05 dataPacked05 187 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_187_a4 ?_
  refine accept mean05_187_a3 ?_
  refine accept mean05_187_a2 ?_
  refine accept mean05_187_b4 ?_
  refine accept mean05_187_b3 ?_
  refine accept mean05_187_b2 ?_
  simp

private theorem mean05_188_a4 : check data05 dataPacked05 188 (Count.a4 188) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_188_a3 : check data05 dataPacked05 188 (Count.a3 188) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_188_a2 : check data05 dataPacked05 188 (Count.a2 188) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_188_b4 : check data05 dataPacked05 188 (Count.b4 188) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_188_b3 : check data05 dataPacked05 188 (Count.b3 188) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_188_b2 : check data05 dataPacked05 188 (Count.b2 188) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_188 : core data05 dataPacked05 188 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_188_a4 ?_
  refine accept mean05_188_a3 ?_
  refine accept mean05_188_a2 ?_
  refine accept mean05_188_b4 ?_
  refine accept mean05_188_b3 ?_
  refine accept mean05_188_b2 ?_
  simp

private theorem mean05_189_a4 : check data05 dataPacked05 189 (Count.a4 189) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_189_a3 : check data05 dataPacked05 189 (Count.a3 189) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_189_a2 : check data05 dataPacked05 189 (Count.a2 189) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_189_b4 : check data05 dataPacked05 189 (Count.b4 189) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_189_b3 : check data05 dataPacked05 189 (Count.b3 189) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_189_b2 : check data05 dataPacked05 189 (Count.b2 189) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_189 : core data05 dataPacked05 189 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_189_a4 ?_
  refine accept mean05_189_a3 ?_
  refine accept mean05_189_a2 ?_
  refine accept mean05_189_b4 ?_
  refine accept mean05_189_b3 ?_
  refine accept mean05_189_b2 ?_
  simp

private theorem mean05_190_a4 : check data05 dataPacked05 190 (Count.a4 190) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_190_a3 : check data05 dataPacked05 190 (Count.a3 190) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_190_a2 : check data05 dataPacked05 190 (Count.a2 190) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_190_b4 : check data05 dataPacked05 190 (Count.b4 190) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_190_b3 : check data05 dataPacked05 190 (Count.b3 190) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_190_b2 : check data05 dataPacked05 190 (Count.b2 190) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_190 : core data05 dataPacked05 190 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_190_a4 ?_
  refine accept mean05_190_a3 ?_
  refine accept mean05_190_a2 ?_
  refine accept mean05_190_b4 ?_
  refine accept mean05_190_b3 ?_
  refine accept mean05_190_b2 ?_
  simp

private theorem mean05_191_a4 : check data05 dataPacked05 191 (Count.a4 191) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_191_a3 : check data05 dataPacked05 191 (Count.a3 191) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_191_a2 : check data05 dataPacked05 191 (Count.a2 191) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_191_b4 : check data05 dataPacked05 191 (Count.b4 191) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_191_b3 : check data05 dataPacked05 191 (Count.b3 191) = true := fast_check _ (by decide +kernel) (by decide +kernel)
private theorem mean05_191_b2 : check data05 dataPacked05 191 (Count.b2 191) = true := fast_check _ (by decide +kernel) (by decide +kernel)

private theorem mean05_191 : core data05 dataPacked05 191 = true := by
  apply List.all_eq_true.mpr
  refine accept mean05_191_a4 ?_
  refine accept mean05_191_a3 ?_
  refine accept mean05_191_a2 ?_
  refine accept mean05_191_b4 ?_
  refine accept mean05_191_b3 ?_
  refine accept mean05_191_b2 ?_
  simp

theorem spanE05V184 : Segment data05 dataPacked05 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean05_184)
  (single mean05_185))
  (join 186 1 1
  (single mean05_186)
  (single mean05_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean05_188)
  (single mean05_189))
  (join 190 1 1
  (single mean05_190)
  (single mean05_191))))

end Reservations.Exterior.CertKernel.Ultra
