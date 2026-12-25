import Reservations.UltraData13
import Reservations.TestU240
import Reservations.Numeric.E13V264
import Reservations.Numeric.E13V272
import Reservations.Numeric.E13V280
import Reservations.Numeric.E13V288
import Reservations.Numeric.E13V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean13_264 : core data13 dataPacked13 264 = true :=
  numericU264 Numeric.ok_13_264_a4 Numeric.ok_13_264_a3 Numeric.ok_13_264_b4 Numeric.ok_13_264_b3
private theorem mean13_265 : core data13 dataPacked13 265 = true :=
  numericU265 Numeric.ok_13_265_a4 Numeric.ok_13_265_a3 Numeric.ok_13_265_b4 Numeric.ok_13_265_b3
private theorem mean13_266 : core data13 dataPacked13 266 = true :=
  numericU266 Numeric.ok_13_266_a4 Numeric.ok_13_266_a3 Numeric.ok_13_266_b4 Numeric.ok_13_266_b3
private theorem mean13_267 : core data13 dataPacked13 267 = true :=
  numericU267 Numeric.ok_13_267_a4 Numeric.ok_13_267_a3 Numeric.ok_13_267_b4 Numeric.ok_13_267_b3
private theorem mean13_268 : core data13 dataPacked13 268 = true :=
  numericU268 Numeric.ok_13_268_a4 Numeric.ok_13_268_a3 Numeric.ok_13_268_b4 Numeric.ok_13_268_b3
private theorem mean13_269 : core data13 dataPacked13 269 = true :=
  numericU269 Numeric.ok_13_269_a4 Numeric.ok_13_269_a3 Numeric.ok_13_269_b4 Numeric.ok_13_269_b3
private theorem mean13_270 : core data13 dataPacked13 270 = true :=
  numericU270 Numeric.ok_13_270_a4 Numeric.ok_13_270_a3 Numeric.ok_13_270_b4 Numeric.ok_13_270_b3
private theorem mean13_271 : core data13 dataPacked13 271 = true :=
  numericU271 Numeric.ok_13_271_a4 Numeric.ok_13_271_a3 Numeric.ok_13_271_b4 Numeric.ok_13_271_b3

theorem spanE13V264 : Segment data13 dataPacked13 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean13_264)
  (single mean13_265))
  (join 266 1 1
  (single mean13_266)
  (single mean13_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean13_268)
  (single mean13_269))
  (join 270 1 1
  (single mean13_270)
  (single mean13_271))))

private theorem mean13_272 : core data13 dataPacked13 272 = true :=
  numericU272 Numeric.ok_13_272_a4 Numeric.ok_13_272_a3 Numeric.ok_13_272_b4 Numeric.ok_13_272_b3
private theorem mean13_273 : core data13 dataPacked13 273 = true :=
  numericU273 Numeric.ok_13_273_a4 Numeric.ok_13_273_a3 Numeric.ok_13_273_b4 Numeric.ok_13_273_b3
private theorem mean13_274 : core data13 dataPacked13 274 = true :=
  numericU274 Numeric.ok_13_274_a4 Numeric.ok_13_274_a3 Numeric.ok_13_274_b4 Numeric.ok_13_274_b3
private theorem mean13_275 : core data13 dataPacked13 275 = true :=
  numericU275 Numeric.ok_13_275_a4 Numeric.ok_13_275_a3 Numeric.ok_13_275_b4 Numeric.ok_13_275_b3
private theorem mean13_276 : core data13 dataPacked13 276 = true :=
  numericU276 Numeric.ok_13_276_a4 Numeric.ok_13_276_a3 Numeric.ok_13_276_b4 Numeric.ok_13_276_b3
private theorem mean13_277 : core data13 dataPacked13 277 = true :=
  numericU277 Numeric.ok_13_277_a4 Numeric.ok_13_277_a3 Numeric.ok_13_277_b4 Numeric.ok_13_277_b3
private theorem mean13_278 : core data13 dataPacked13 278 = true :=
  numericU278 Numeric.ok_13_278_a4 Numeric.ok_13_278_a3 Numeric.ok_13_278_b4 Numeric.ok_13_278_b3
private theorem mean13_279 : core data13 dataPacked13 279 = true :=
  numericU279 Numeric.ok_13_279_a4 Numeric.ok_13_279_a3 Numeric.ok_13_279_b4 Numeric.ok_13_279_b3

theorem spanE13V272 : Segment data13 dataPacked13 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean13_272)
  (single mean13_273))
  (join 274 1 1
  (single mean13_274)
  (single mean13_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean13_276)
  (single mean13_277))
  (join 278 1 1
  (single mean13_278)
  (single mean13_279))))

private theorem mean13_280 : core data13 dataPacked13 280 = true :=
  numericU280 Numeric.ok_13_280_a4 Numeric.ok_13_280_a3 Numeric.ok_13_280_b4 Numeric.ok_13_280_b3
private theorem mean13_281 : core data13 dataPacked13 281 = true :=
  numericU281 Numeric.ok_13_281_a4 Numeric.ok_13_281_a3 Numeric.ok_13_281_b4 Numeric.ok_13_281_b3
private theorem mean13_282 : core data13 dataPacked13 282 = true :=
  numericU282 Numeric.ok_13_282_a4 Numeric.ok_13_282_a3 Numeric.ok_13_282_b4 Numeric.ok_13_282_b3
private theorem mean13_283 : core data13 dataPacked13 283 = true :=
  numericU283 Numeric.ok_13_283_a4 Numeric.ok_13_283_a3 Numeric.ok_13_283_b4 Numeric.ok_13_283_b3
private theorem mean13_284 : core data13 dataPacked13 284 = true :=
  numericU284 Numeric.ok_13_284_a4 Numeric.ok_13_284_a3 Numeric.ok_13_284_b4 Numeric.ok_13_284_b3
private theorem mean13_285 : core data13 dataPacked13 285 = true :=
  numericU285 Numeric.ok_13_285_a4 Numeric.ok_13_285_a3 Numeric.ok_13_285_b4 Numeric.ok_13_285_b3
private theorem mean13_286 : core data13 dataPacked13 286 = true :=
  numericU286 Numeric.ok_13_286_a4 Numeric.ok_13_286_a3 Numeric.ok_13_286_b4 Numeric.ok_13_286_b3
private theorem mean13_287 : core data13 dataPacked13 287 = true :=
  numericU287 Numeric.ok_13_287_a4 Numeric.ok_13_287_a3 Numeric.ok_13_287_b4 Numeric.ok_13_287_b3

theorem spanE13V280 : Segment data13 dataPacked13 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean13_280)
  (single mean13_281))
  (join 282 1 1
  (single mean13_282)
  (single mean13_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean13_284)
  (single mean13_285))
  (join 286 1 1
  (single mean13_286)
  (single mean13_287))))

private theorem mean13_288 : core data13 dataPacked13 288 = true :=
  numericU288 Numeric.ok_13_288_a4 Numeric.ok_13_288_a3 Numeric.ok_13_288_b4 Numeric.ok_13_288_b3
private theorem mean13_289 : core data13 dataPacked13 289 = true :=
  numericU289 Numeric.ok_13_289_a4 Numeric.ok_13_289_a3 Numeric.ok_13_289_b4 Numeric.ok_13_289_b3
private theorem mean13_290 : core data13 dataPacked13 290 = true :=
  numericU290 Numeric.ok_13_290_a4 Numeric.ok_13_290_a3 Numeric.ok_13_290_b4 Numeric.ok_13_290_b3
private theorem mean13_291 : core data13 dataPacked13 291 = true :=
  numericU291 Numeric.ok_13_291_a4 Numeric.ok_13_291_a3 Numeric.ok_13_291_b4 Numeric.ok_13_291_b3
private theorem mean13_292 : core data13 dataPacked13 292 = true :=
  numericU292 Numeric.ok_13_292_a4 Numeric.ok_13_292_a3 Numeric.ok_13_292_b4 Numeric.ok_13_292_b3
private theorem mean13_293 : core data13 dataPacked13 293 = true :=
  numericU293 Numeric.ok_13_293_a4 Numeric.ok_13_293_a3 Numeric.ok_13_293_b4 Numeric.ok_13_293_b3
private theorem mean13_294 : core data13 dataPacked13 294 = true :=
  numericU294 Numeric.ok_13_294_a4 Numeric.ok_13_294_a3 Numeric.ok_13_294_b4 Numeric.ok_13_294_b3
private theorem mean13_295 : core data13 dataPacked13 295 = true :=
  numericU295 Numeric.ok_13_295_a4 Numeric.ok_13_295_a3 Numeric.ok_13_295_b4 Numeric.ok_13_295_b3

theorem spanE13V288 : Segment data13 dataPacked13 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean13_288)
  (single mean13_289))
  (join 290 1 1
  (single mean13_290)
  (single mean13_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean13_292)
  (single mean13_293))
  (join 294 1 1
  (single mean13_294)
  (single mean13_295))))

private theorem mean13_296 : core data13 dataPacked13 296 = true :=
  numericU296 Numeric.ok_13_296_a4 Numeric.ok_13_296_a3 Numeric.ok_13_296_b4 Numeric.ok_13_296_b3
private theorem mean13_297 : core data13 dataPacked13 297 = true :=
  numericU297 Numeric.ok_13_297_a4 Numeric.ok_13_297_a3 Numeric.ok_13_297_b4 Numeric.ok_13_297_b3
private theorem mean13_298 : core data13 dataPacked13 298 = true :=
  numericU298 Numeric.ok_13_298_a4 Numeric.ok_13_298_a3 Numeric.ok_13_298_b4 Numeric.ok_13_298_b3
private theorem mean13_299 : core data13 dataPacked13 299 = true :=
  numericU299 Numeric.ok_13_299_a4 Numeric.ok_13_299_a3 Numeric.ok_13_299_b4 Numeric.ok_13_299_b3
private theorem mean13_300 : core data13 dataPacked13 300 = true :=
  numericU300 Numeric.ok_13_300_a4 Numeric.ok_13_300_b4

theorem spanE13V296 : Segment data13 dataPacked13 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean13_296)
  (single mean13_297))
  (join 298 1 2
  (single mean13_298)
  (join 299 1 1
  (single mean13_299)
  (single mean13_300))))


end Reservations.Exterior.CertKernel.Ultra
