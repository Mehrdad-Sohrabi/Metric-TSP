import Reservations.UltraData15
import Reservations.TestU240
import Reservations.Numeric.E15V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean15_296 : core data15 dataPacked15 296 = true :=
  numericU296 Numeric.ok_15_296_a4 Numeric.ok_15_296_a3 Numeric.ok_15_296_b4 Numeric.ok_15_296_b3
private theorem mean15_297 : core data15 dataPacked15 297 = true :=
  numericU297 Numeric.ok_15_297_a4 Numeric.ok_15_297_a3 Numeric.ok_15_297_b4 Numeric.ok_15_297_b3
private theorem mean15_298 : core data15 dataPacked15 298 = true :=
  numericU298 Numeric.ok_15_298_a4 Numeric.ok_15_298_a3 Numeric.ok_15_298_b4 Numeric.ok_15_298_b3
private theorem mean15_299 : core data15 dataPacked15 299 = true :=
  numericU299 Numeric.ok_15_299_a4 Numeric.ok_15_299_a3 Numeric.ok_15_299_b4 Numeric.ok_15_299_b3
private theorem mean15_300 : core data15 dataPacked15 300 = true :=
  numericU300 Numeric.ok_15_300_a4 Numeric.ok_15_300_b4

theorem spanE15V296 : Segment data15 dataPacked15 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean15_296)
  (single mean15_297))
  (join 298 1 2
  (single mean15_298)
  (join 299 1 1
  (single mean15_299)
  (single mean15_300))))


end Reservations.Exterior.CertKernel.Ultra
