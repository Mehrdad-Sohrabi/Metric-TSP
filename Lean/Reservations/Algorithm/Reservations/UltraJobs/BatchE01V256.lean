import Reservations.UltraData01
import Reservations.TestU240
import Reservations.Numeric.E01V256
import Reservations.Numeric.E01V264
import Reservations.Numeric.E01V272
import Reservations.Numeric.E01V280
import Reservations.Numeric.E01V288
import Reservations.Numeric.E01V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean01_256 : core data01 dataPacked01 256 = true :=
  numericU256 Numeric.ok_01_256_a4 Numeric.ok_01_256_a3 Numeric.ok_01_256_b4 Numeric.ok_01_256_b3
private theorem mean01_257 : core data01 dataPacked01 257 = true :=
  numericU257 Numeric.ok_01_257_a4 Numeric.ok_01_257_a3 Numeric.ok_01_257_b4 Numeric.ok_01_257_b3
private theorem mean01_258 : core data01 dataPacked01 258 = true :=
  numericU258 Numeric.ok_01_258_a4 Numeric.ok_01_258_a3 Numeric.ok_01_258_b4 Numeric.ok_01_258_b3
private theorem mean01_259 : core data01 dataPacked01 259 = true :=
  numericU259 Numeric.ok_01_259_a4 Numeric.ok_01_259_a3 Numeric.ok_01_259_b4 Numeric.ok_01_259_b3
private theorem mean01_260 : core data01 dataPacked01 260 = true :=
  numericU260 Numeric.ok_01_260_a4 Numeric.ok_01_260_a3 Numeric.ok_01_260_b4 Numeric.ok_01_260_b3
private theorem mean01_261 : core data01 dataPacked01 261 = true :=
  numericU261 Numeric.ok_01_261_a4 Numeric.ok_01_261_a3 Numeric.ok_01_261_b4 Numeric.ok_01_261_b3
private theorem mean01_262 : core data01 dataPacked01 262 = true :=
  numericU262 Numeric.ok_01_262_a4 Numeric.ok_01_262_a3 Numeric.ok_01_262_b4 Numeric.ok_01_262_b3
private theorem mean01_263 : core data01 dataPacked01 263 = true :=
  numericU263 Numeric.ok_01_263_a4 Numeric.ok_01_263_a3 Numeric.ok_01_263_b4 Numeric.ok_01_263_b3

theorem spanE01V256 : Segment data01 dataPacked01 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean01_256)
  (single mean01_257))
  (join 258 1 1
  (single mean01_258)
  (single mean01_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean01_260)
  (single mean01_261))
  (join 262 1 1
  (single mean01_262)
  (single mean01_263))))

private theorem mean01_264 : core data01 dataPacked01 264 = true :=
  numericU264 Numeric.ok_01_264_a4 Numeric.ok_01_264_a3 Numeric.ok_01_264_b4 Numeric.ok_01_264_b3
private theorem mean01_265 : core data01 dataPacked01 265 = true :=
  numericU265 Numeric.ok_01_265_a4 Numeric.ok_01_265_a3 Numeric.ok_01_265_b4 Numeric.ok_01_265_b3
private theorem mean01_266 : core data01 dataPacked01 266 = true :=
  numericU266 Numeric.ok_01_266_a4 Numeric.ok_01_266_a3 Numeric.ok_01_266_b4 Numeric.ok_01_266_b3
private theorem mean01_267 : core data01 dataPacked01 267 = true :=
  numericU267 Numeric.ok_01_267_a4 Numeric.ok_01_267_a3 Numeric.ok_01_267_b4 Numeric.ok_01_267_b3
private theorem mean01_268 : core data01 dataPacked01 268 = true :=
  numericU268 Numeric.ok_01_268_a4 Numeric.ok_01_268_a3 Numeric.ok_01_268_b4 Numeric.ok_01_268_b3
private theorem mean01_269 : core data01 dataPacked01 269 = true :=
  numericU269 Numeric.ok_01_269_a4 Numeric.ok_01_269_a3 Numeric.ok_01_269_b4 Numeric.ok_01_269_b3
private theorem mean01_270 : core data01 dataPacked01 270 = true :=
  numericU270 Numeric.ok_01_270_a4 Numeric.ok_01_270_a3 Numeric.ok_01_270_b4 Numeric.ok_01_270_b3
private theorem mean01_271 : core data01 dataPacked01 271 = true :=
  numericU271 Numeric.ok_01_271_a4 Numeric.ok_01_271_a3 Numeric.ok_01_271_b4 Numeric.ok_01_271_b3

theorem spanE01V264 : Segment data01 dataPacked01 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean01_264)
  (single mean01_265))
  (join 266 1 1
  (single mean01_266)
  (single mean01_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean01_268)
  (single mean01_269))
  (join 270 1 1
  (single mean01_270)
  (single mean01_271))))

private theorem mean01_272 : core data01 dataPacked01 272 = true :=
  numericU272 Numeric.ok_01_272_a4 Numeric.ok_01_272_a3 Numeric.ok_01_272_b4 Numeric.ok_01_272_b3
private theorem mean01_273 : core data01 dataPacked01 273 = true :=
  numericU273 Numeric.ok_01_273_a4 Numeric.ok_01_273_a3 Numeric.ok_01_273_b4 Numeric.ok_01_273_b3
private theorem mean01_274 : core data01 dataPacked01 274 = true :=
  numericU274 Numeric.ok_01_274_a4 Numeric.ok_01_274_a3 Numeric.ok_01_274_b4 Numeric.ok_01_274_b3
private theorem mean01_275 : core data01 dataPacked01 275 = true :=
  numericU275 Numeric.ok_01_275_a4 Numeric.ok_01_275_a3 Numeric.ok_01_275_b4 Numeric.ok_01_275_b3
private theorem mean01_276 : core data01 dataPacked01 276 = true :=
  numericU276 Numeric.ok_01_276_a4 Numeric.ok_01_276_a3 Numeric.ok_01_276_b4 Numeric.ok_01_276_b3
private theorem mean01_277 : core data01 dataPacked01 277 = true :=
  numericU277 Numeric.ok_01_277_a4 Numeric.ok_01_277_a3 Numeric.ok_01_277_b4 Numeric.ok_01_277_b3
private theorem mean01_278 : core data01 dataPacked01 278 = true :=
  numericU278 Numeric.ok_01_278_a4 Numeric.ok_01_278_a3 Numeric.ok_01_278_b4 Numeric.ok_01_278_b3
private theorem mean01_279 : core data01 dataPacked01 279 = true :=
  numericU279 Numeric.ok_01_279_a4 Numeric.ok_01_279_a3 Numeric.ok_01_279_b4 Numeric.ok_01_279_b3

theorem spanE01V272 : Segment data01 dataPacked01 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean01_272)
  (single mean01_273))
  (join 274 1 1
  (single mean01_274)
  (single mean01_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean01_276)
  (single mean01_277))
  (join 278 1 1
  (single mean01_278)
  (single mean01_279))))

private theorem mean01_280 : core data01 dataPacked01 280 = true :=
  numericU280 Numeric.ok_01_280_a4 Numeric.ok_01_280_a3 Numeric.ok_01_280_b4 Numeric.ok_01_280_b3
private theorem mean01_281 : core data01 dataPacked01 281 = true :=
  numericU281 Numeric.ok_01_281_a4 Numeric.ok_01_281_a3 Numeric.ok_01_281_b4 Numeric.ok_01_281_b3
private theorem mean01_282 : core data01 dataPacked01 282 = true :=
  numericU282 Numeric.ok_01_282_a4 Numeric.ok_01_282_a3 Numeric.ok_01_282_b4 Numeric.ok_01_282_b3
private theorem mean01_283 : core data01 dataPacked01 283 = true :=
  numericU283 Numeric.ok_01_283_a4 Numeric.ok_01_283_a3 Numeric.ok_01_283_b4 Numeric.ok_01_283_b3
private theorem mean01_284 : core data01 dataPacked01 284 = true :=
  numericU284 Numeric.ok_01_284_a4 Numeric.ok_01_284_a3 Numeric.ok_01_284_b4 Numeric.ok_01_284_b3
private theorem mean01_285 : core data01 dataPacked01 285 = true :=
  numericU285 Numeric.ok_01_285_a4 Numeric.ok_01_285_a3 Numeric.ok_01_285_b4 Numeric.ok_01_285_b3
private theorem mean01_286 : core data01 dataPacked01 286 = true :=
  numericU286 Numeric.ok_01_286_a4 Numeric.ok_01_286_a3 Numeric.ok_01_286_b4 Numeric.ok_01_286_b3
private theorem mean01_287 : core data01 dataPacked01 287 = true :=
  numericU287 Numeric.ok_01_287_a4 Numeric.ok_01_287_a3 Numeric.ok_01_287_b4 Numeric.ok_01_287_b3

theorem spanE01V280 : Segment data01 dataPacked01 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean01_280)
  (single mean01_281))
  (join 282 1 1
  (single mean01_282)
  (single mean01_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean01_284)
  (single mean01_285))
  (join 286 1 1
  (single mean01_286)
  (single mean01_287))))

private theorem mean01_288 : core data01 dataPacked01 288 = true :=
  numericU288 Numeric.ok_01_288_a4 Numeric.ok_01_288_a3 Numeric.ok_01_288_b4 Numeric.ok_01_288_b3
private theorem mean01_289 : core data01 dataPacked01 289 = true :=
  numericU289 Numeric.ok_01_289_a4 Numeric.ok_01_289_a3 Numeric.ok_01_289_b4 Numeric.ok_01_289_b3
private theorem mean01_290 : core data01 dataPacked01 290 = true :=
  numericU290 Numeric.ok_01_290_a4 Numeric.ok_01_290_a3 Numeric.ok_01_290_b4 Numeric.ok_01_290_b3
private theorem mean01_291 : core data01 dataPacked01 291 = true :=
  numericU291 Numeric.ok_01_291_a4 Numeric.ok_01_291_a3 Numeric.ok_01_291_b4 Numeric.ok_01_291_b3
private theorem mean01_292 : core data01 dataPacked01 292 = true :=
  numericU292 Numeric.ok_01_292_a4 Numeric.ok_01_292_a3 Numeric.ok_01_292_b4 Numeric.ok_01_292_b3
private theorem mean01_293 : core data01 dataPacked01 293 = true :=
  numericU293 Numeric.ok_01_293_a4 Numeric.ok_01_293_a3 Numeric.ok_01_293_b4 Numeric.ok_01_293_b3
private theorem mean01_294 : core data01 dataPacked01 294 = true :=
  numericU294 Numeric.ok_01_294_a4 Numeric.ok_01_294_a3 Numeric.ok_01_294_b4 Numeric.ok_01_294_b3
private theorem mean01_295 : core data01 dataPacked01 295 = true :=
  numericU295 Numeric.ok_01_295_a4 Numeric.ok_01_295_a3 Numeric.ok_01_295_b4 Numeric.ok_01_295_b3

theorem spanE01V288 : Segment data01 dataPacked01 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean01_288)
  (single mean01_289))
  (join 290 1 1
  (single mean01_290)
  (single mean01_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean01_292)
  (single mean01_293))
  (join 294 1 1
  (single mean01_294)
  (single mean01_295))))

private theorem mean01_296 : core data01 dataPacked01 296 = true :=
  numericU296 Numeric.ok_01_296_a4 Numeric.ok_01_296_a3 Numeric.ok_01_296_b4 Numeric.ok_01_296_b3
private theorem mean01_297 : core data01 dataPacked01 297 = true :=
  numericU297 Numeric.ok_01_297_a4 Numeric.ok_01_297_a3 Numeric.ok_01_297_b4 Numeric.ok_01_297_b3
private theorem mean01_298 : core data01 dataPacked01 298 = true :=
  numericU298 Numeric.ok_01_298_a4 Numeric.ok_01_298_a3 Numeric.ok_01_298_b4 Numeric.ok_01_298_b3
private theorem mean01_299 : core data01 dataPacked01 299 = true :=
  numericU299 Numeric.ok_01_299_a4 Numeric.ok_01_299_a3 Numeric.ok_01_299_b4 Numeric.ok_01_299_b3
private theorem mean01_300 : core data01 dataPacked01 300 = true :=
  numericU300 Numeric.ok_01_300_a4 Numeric.ok_01_300_b4

theorem spanE01V296 : Segment data01 dataPacked01 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean01_296)
  (single mean01_297))
  (join 298 1 2
  (single mean01_298)
  (join 299 1 1
  (single mean01_299)
  (single mean01_300))))


end Reservations.Exterior.CertKernel.Ultra
