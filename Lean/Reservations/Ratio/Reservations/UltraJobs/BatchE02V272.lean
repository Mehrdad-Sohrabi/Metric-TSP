import Reservations.UltraData02
import Reservations.TestU240
import Reservations.Numeric.E02V272
import Reservations.Numeric.E02V280
import Reservations.Numeric.E02V288
import Reservations.Numeric.E02V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean02_272 : core data02 dataPacked02 272 = true :=
  numericU272 Numeric.ok_02_272_a4 Numeric.ok_02_272_a3 Numeric.ok_02_272_b4 Numeric.ok_02_272_b3
private theorem mean02_273 : core data02 dataPacked02 273 = true :=
  numericU273 Numeric.ok_02_273_a4 Numeric.ok_02_273_a3 Numeric.ok_02_273_b4 Numeric.ok_02_273_b3
private theorem mean02_274 : core data02 dataPacked02 274 = true :=
  numericU274 Numeric.ok_02_274_a4 Numeric.ok_02_274_a3 Numeric.ok_02_274_b4 Numeric.ok_02_274_b3
private theorem mean02_275 : core data02 dataPacked02 275 = true :=
  numericU275 Numeric.ok_02_275_a4 Numeric.ok_02_275_a3 Numeric.ok_02_275_b4 Numeric.ok_02_275_b3
private theorem mean02_276 : core data02 dataPacked02 276 = true :=
  numericU276 Numeric.ok_02_276_a4 Numeric.ok_02_276_a3 Numeric.ok_02_276_b4 Numeric.ok_02_276_b3
private theorem mean02_277 : core data02 dataPacked02 277 = true :=
  numericU277 Numeric.ok_02_277_a4 Numeric.ok_02_277_a3 Numeric.ok_02_277_b4 Numeric.ok_02_277_b3
private theorem mean02_278 : core data02 dataPacked02 278 = true :=
  numericU278 Numeric.ok_02_278_a4 Numeric.ok_02_278_a3 Numeric.ok_02_278_b4 Numeric.ok_02_278_b3
private theorem mean02_279 : core data02 dataPacked02 279 = true :=
  numericU279 Numeric.ok_02_279_a4 Numeric.ok_02_279_a3 Numeric.ok_02_279_b4 Numeric.ok_02_279_b3

theorem spanE02V272 : Segment data02 dataPacked02 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean02_272)
  (single mean02_273))
  (join 274 1 1
  (single mean02_274)
  (single mean02_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean02_276)
  (single mean02_277))
  (join 278 1 1
  (single mean02_278)
  (single mean02_279))))

private theorem mean02_280 : core data02 dataPacked02 280 = true :=
  numericU280 Numeric.ok_02_280_a4 Numeric.ok_02_280_a3 Numeric.ok_02_280_b4 Numeric.ok_02_280_b3
private theorem mean02_281 : core data02 dataPacked02 281 = true :=
  numericU281 Numeric.ok_02_281_a4 Numeric.ok_02_281_a3 Numeric.ok_02_281_b4 Numeric.ok_02_281_b3
private theorem mean02_282 : core data02 dataPacked02 282 = true :=
  numericU282 Numeric.ok_02_282_a4 Numeric.ok_02_282_a3 Numeric.ok_02_282_b4 Numeric.ok_02_282_b3
private theorem mean02_283 : core data02 dataPacked02 283 = true :=
  numericU283 Numeric.ok_02_283_a4 Numeric.ok_02_283_a3 Numeric.ok_02_283_b4 Numeric.ok_02_283_b3
private theorem mean02_284 : core data02 dataPacked02 284 = true :=
  numericU284 Numeric.ok_02_284_a4 Numeric.ok_02_284_a3 Numeric.ok_02_284_b4 Numeric.ok_02_284_b3
private theorem mean02_285 : core data02 dataPacked02 285 = true :=
  numericU285 Numeric.ok_02_285_a4 Numeric.ok_02_285_a3 Numeric.ok_02_285_b4 Numeric.ok_02_285_b3
private theorem mean02_286 : core data02 dataPacked02 286 = true :=
  numericU286 Numeric.ok_02_286_a4 Numeric.ok_02_286_a3 Numeric.ok_02_286_b4 Numeric.ok_02_286_b3
private theorem mean02_287 : core data02 dataPacked02 287 = true :=
  numericU287 Numeric.ok_02_287_a4 Numeric.ok_02_287_a3 Numeric.ok_02_287_b4 Numeric.ok_02_287_b3

theorem spanE02V280 : Segment data02 dataPacked02 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean02_280)
  (single mean02_281))
  (join 282 1 1
  (single mean02_282)
  (single mean02_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean02_284)
  (single mean02_285))
  (join 286 1 1
  (single mean02_286)
  (single mean02_287))))

private theorem mean02_288 : core data02 dataPacked02 288 = true :=
  numericU288 Numeric.ok_02_288_a4 Numeric.ok_02_288_a3 Numeric.ok_02_288_b4 Numeric.ok_02_288_b3
private theorem mean02_289 : core data02 dataPacked02 289 = true :=
  numericU289 Numeric.ok_02_289_a4 Numeric.ok_02_289_a3 Numeric.ok_02_289_b4 Numeric.ok_02_289_b3
private theorem mean02_290 : core data02 dataPacked02 290 = true :=
  numericU290 Numeric.ok_02_290_a4 Numeric.ok_02_290_a3 Numeric.ok_02_290_b4 Numeric.ok_02_290_b3
private theorem mean02_291 : core data02 dataPacked02 291 = true :=
  numericU291 Numeric.ok_02_291_a4 Numeric.ok_02_291_a3 Numeric.ok_02_291_b4 Numeric.ok_02_291_b3
private theorem mean02_292 : core data02 dataPacked02 292 = true :=
  numericU292 Numeric.ok_02_292_a4 Numeric.ok_02_292_a3 Numeric.ok_02_292_b4 Numeric.ok_02_292_b3
private theorem mean02_293 : core data02 dataPacked02 293 = true :=
  numericU293 Numeric.ok_02_293_a4 Numeric.ok_02_293_a3 Numeric.ok_02_293_b4 Numeric.ok_02_293_b3
private theorem mean02_294 : core data02 dataPacked02 294 = true :=
  numericU294 Numeric.ok_02_294_a4 Numeric.ok_02_294_a3 Numeric.ok_02_294_b4 Numeric.ok_02_294_b3
private theorem mean02_295 : core data02 dataPacked02 295 = true :=
  numericU295 Numeric.ok_02_295_a4 Numeric.ok_02_295_a3 Numeric.ok_02_295_b4 Numeric.ok_02_295_b3

theorem spanE02V288 : Segment data02 dataPacked02 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean02_288)
  (single mean02_289))
  (join 290 1 1
  (single mean02_290)
  (single mean02_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean02_292)
  (single mean02_293))
  (join 294 1 1
  (single mean02_294)
  (single mean02_295))))

private theorem mean02_296 : core data02 dataPacked02 296 = true :=
  numericU296 Numeric.ok_02_296_a4 Numeric.ok_02_296_a3 Numeric.ok_02_296_b4 Numeric.ok_02_296_b3
private theorem mean02_297 : core data02 dataPacked02 297 = true :=
  numericU297 Numeric.ok_02_297_a4 Numeric.ok_02_297_a3 Numeric.ok_02_297_b4 Numeric.ok_02_297_b3
private theorem mean02_298 : core data02 dataPacked02 298 = true :=
  numericU298 Numeric.ok_02_298_a4 Numeric.ok_02_298_a3 Numeric.ok_02_298_b4 Numeric.ok_02_298_b3
private theorem mean02_299 : core data02 dataPacked02 299 = true :=
  numericU299 Numeric.ok_02_299_a4 Numeric.ok_02_299_a3 Numeric.ok_02_299_b4 Numeric.ok_02_299_b3
private theorem mean02_300 : core data02 dataPacked02 300 = true :=
  numericU300 Numeric.ok_02_300_a4 Numeric.ok_02_300_b4

theorem spanE02V296 : Segment data02 dataPacked02 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean02_296)
  (single mean02_297))
  (join 298 1 2
  (single mean02_298)
  (join 299 1 1
  (single mean02_299)
  (single mean02_300))))


end Reservations.Exterior.CertKernel.Ultra
