import Reservations.UltraData14
import Reservations.TestU240
import Reservations.Numeric.E14V280
import Reservations.Numeric.E14V288
import Reservations.Numeric.E14V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean14_280 : core data14 dataPacked14 280 = true :=
  numericU280 Numeric.ok_14_280_a4 Numeric.ok_14_280_a3 Numeric.ok_14_280_b4 Numeric.ok_14_280_b3
private theorem mean14_281 : core data14 dataPacked14 281 = true :=
  numericU281 Numeric.ok_14_281_a4 Numeric.ok_14_281_a3 Numeric.ok_14_281_b4 Numeric.ok_14_281_b3
private theorem mean14_282 : core data14 dataPacked14 282 = true :=
  numericU282 Numeric.ok_14_282_a4 Numeric.ok_14_282_a3 Numeric.ok_14_282_b4 Numeric.ok_14_282_b3
private theorem mean14_283 : core data14 dataPacked14 283 = true :=
  numericU283 Numeric.ok_14_283_a4 Numeric.ok_14_283_a3 Numeric.ok_14_283_b4 Numeric.ok_14_283_b3
private theorem mean14_284 : core data14 dataPacked14 284 = true :=
  numericU284 Numeric.ok_14_284_a4 Numeric.ok_14_284_a3 Numeric.ok_14_284_b4 Numeric.ok_14_284_b3
private theorem mean14_285 : core data14 dataPacked14 285 = true :=
  numericU285 Numeric.ok_14_285_a4 Numeric.ok_14_285_a3 Numeric.ok_14_285_b4 Numeric.ok_14_285_b3
private theorem mean14_286 : core data14 dataPacked14 286 = true :=
  numericU286 Numeric.ok_14_286_a4 Numeric.ok_14_286_a3 Numeric.ok_14_286_b4 Numeric.ok_14_286_b3
private theorem mean14_287 : core data14 dataPacked14 287 = true :=
  numericU287 Numeric.ok_14_287_a4 Numeric.ok_14_287_a3 Numeric.ok_14_287_b4 Numeric.ok_14_287_b3

theorem spanE14V280 : Segment data14 dataPacked14 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean14_280)
  (single mean14_281))
  (join 282 1 1
  (single mean14_282)
  (single mean14_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean14_284)
  (single mean14_285))
  (join 286 1 1
  (single mean14_286)
  (single mean14_287))))

private theorem mean14_288 : core data14 dataPacked14 288 = true :=
  numericU288 Numeric.ok_14_288_a4 Numeric.ok_14_288_a3 Numeric.ok_14_288_b4 Numeric.ok_14_288_b3
private theorem mean14_289 : core data14 dataPacked14 289 = true :=
  numericU289 Numeric.ok_14_289_a4 Numeric.ok_14_289_a3 Numeric.ok_14_289_b4 Numeric.ok_14_289_b3
private theorem mean14_290 : core data14 dataPacked14 290 = true :=
  numericU290 Numeric.ok_14_290_a4 Numeric.ok_14_290_a3 Numeric.ok_14_290_b4 Numeric.ok_14_290_b3
private theorem mean14_291 : core data14 dataPacked14 291 = true :=
  numericU291 Numeric.ok_14_291_a4 Numeric.ok_14_291_a3 Numeric.ok_14_291_b4 Numeric.ok_14_291_b3
private theorem mean14_292 : core data14 dataPacked14 292 = true :=
  numericU292 Numeric.ok_14_292_a4 Numeric.ok_14_292_a3 Numeric.ok_14_292_b4 Numeric.ok_14_292_b3
private theorem mean14_293 : core data14 dataPacked14 293 = true :=
  numericU293 Numeric.ok_14_293_a4 Numeric.ok_14_293_a3 Numeric.ok_14_293_b4 Numeric.ok_14_293_b3
private theorem mean14_294 : core data14 dataPacked14 294 = true :=
  numericU294 Numeric.ok_14_294_a4 Numeric.ok_14_294_a3 Numeric.ok_14_294_b4 Numeric.ok_14_294_b3
private theorem mean14_295 : core data14 dataPacked14 295 = true :=
  numericU295 Numeric.ok_14_295_a4 Numeric.ok_14_295_a3 Numeric.ok_14_295_b4 Numeric.ok_14_295_b3

theorem spanE14V288 : Segment data14 dataPacked14 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean14_288)
  (single mean14_289))
  (join 290 1 1
  (single mean14_290)
  (single mean14_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean14_292)
  (single mean14_293))
  (join 294 1 1
  (single mean14_294)
  (single mean14_295))))

private theorem mean14_296 : core data14 dataPacked14 296 = true :=
  numericU296 Numeric.ok_14_296_a4 Numeric.ok_14_296_a3 Numeric.ok_14_296_b4 Numeric.ok_14_296_b3
private theorem mean14_297 : core data14 dataPacked14 297 = true :=
  numericU297 Numeric.ok_14_297_a4 Numeric.ok_14_297_a3 Numeric.ok_14_297_b4 Numeric.ok_14_297_b3
private theorem mean14_298 : core data14 dataPacked14 298 = true :=
  numericU298 Numeric.ok_14_298_a4 Numeric.ok_14_298_a3 Numeric.ok_14_298_b4 Numeric.ok_14_298_b3
private theorem mean14_299 : core data14 dataPacked14 299 = true :=
  numericU299 Numeric.ok_14_299_a4 Numeric.ok_14_299_a3 Numeric.ok_14_299_b4 Numeric.ok_14_299_b3
private theorem mean14_300 : core data14 dataPacked14 300 = true :=
  numericU300 Numeric.ok_14_300_a4 Numeric.ok_14_300_b4

theorem spanE14V296 : Segment data14 dataPacked14 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean14_296)
  (single mean14_297))
  (join 298 1 2
  (single mean14_298)
  (join 299 1 1
  (single mean14_299)
  (single mean14_300))))


end Reservations.Exterior.CertKernel.Ultra
