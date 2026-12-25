import Reservations.UltraData07
import Reservations.TestU160
import Reservations.Numeric.E07V232

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean07_232 : core data07 dataPacked07 232 = true :=
  numericU232 Numeric.ok_07_232_a4 Numeric.ok_07_232_a3 Numeric.ok_07_232_b4 Numeric.ok_07_232_b3
private theorem mean07_233 : core data07 dataPacked07 233 = true :=
  numericU233 Numeric.ok_07_233_a4 Numeric.ok_07_233_a3 Numeric.ok_07_233_b4 Numeric.ok_07_233_b3
private theorem mean07_234 : core data07 dataPacked07 234 = true :=
  numericU234 Numeric.ok_07_234_a4 Numeric.ok_07_234_a3 Numeric.ok_07_234_b4 Numeric.ok_07_234_b3
private theorem mean07_235 : core data07 dataPacked07 235 = true :=
  numericU235 Numeric.ok_07_235_a4 Numeric.ok_07_235_a3 Numeric.ok_07_235_b4 Numeric.ok_07_235_b3
private theorem mean07_236 : core data07 dataPacked07 236 = true :=
  numericU236 Numeric.ok_07_236_a4 Numeric.ok_07_236_a3 Numeric.ok_07_236_b4 Numeric.ok_07_236_b3
private theorem mean07_237 : core data07 dataPacked07 237 = true :=
  numericU237 Numeric.ok_07_237_a4 Numeric.ok_07_237_a3 Numeric.ok_07_237_b4 Numeric.ok_07_237_b3
private theorem mean07_238 : core data07 dataPacked07 238 = true :=
  numericU238 Numeric.ok_07_238_a4 Numeric.ok_07_238_a3 Numeric.ok_07_238_b4 Numeric.ok_07_238_b3
private theorem mean07_239 : core data07 dataPacked07 239 = true :=
  numericU239 Numeric.ok_07_239_a4 Numeric.ok_07_239_a3 Numeric.ok_07_239_b4 Numeric.ok_07_239_b3

theorem spanE07V232 : Segment data07 dataPacked07 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean07_232)
  (single mean07_233))
  (join 234 1 1
  (single mean07_234)
  (single mean07_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean07_236)
  (single mean07_237))
  (join 238 1 1
  (single mean07_238)
  (single mean07_239))))


end Reservations.Exterior.CertKernel.Ultra
