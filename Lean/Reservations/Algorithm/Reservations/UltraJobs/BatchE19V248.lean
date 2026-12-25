import Reservations.UltraData19
import Reservations.TestU240
import Reservations.Numeric.E19V248
import Reservations.Numeric.E19V256
import Reservations.Numeric.E19V264
import Reservations.Numeric.E19V272
import Reservations.Numeric.E19V280
import Reservations.Numeric.E19V288
import Reservations.Numeric.E19V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean19_248 : core data19 dataPacked19 248 = true :=
  numericU248 Numeric.ok_19_248_a4 Numeric.ok_19_248_a3 Numeric.ok_19_248_b4 Numeric.ok_19_248_b3
private theorem mean19_249 : core data19 dataPacked19 249 = true :=
  numericU249 Numeric.ok_19_249_a4 Numeric.ok_19_249_a3 Numeric.ok_19_249_b4 Numeric.ok_19_249_b3
private theorem mean19_250 : core data19 dataPacked19 250 = true :=
  numericU250 Numeric.ok_19_250_a4 Numeric.ok_19_250_a3 Numeric.ok_19_250_b4 Numeric.ok_19_250_b3
private theorem mean19_251 : core data19 dataPacked19 251 = true :=
  numericU251 Numeric.ok_19_251_a4 Numeric.ok_19_251_a3 Numeric.ok_19_251_b4 Numeric.ok_19_251_b3
private theorem mean19_252 : core data19 dataPacked19 252 = true :=
  numericU252 Numeric.ok_19_252_a4 Numeric.ok_19_252_a3 Numeric.ok_19_252_b4 Numeric.ok_19_252_b3
private theorem mean19_253 : core data19 dataPacked19 253 = true :=
  numericU253 Numeric.ok_19_253_a4 Numeric.ok_19_253_a3 Numeric.ok_19_253_b4 Numeric.ok_19_253_b3
private theorem mean19_254 : core data19 dataPacked19 254 = true :=
  numericU254 Numeric.ok_19_254_a4 Numeric.ok_19_254_a3 Numeric.ok_19_254_b4 Numeric.ok_19_254_b3
private theorem mean19_255 : core data19 dataPacked19 255 = true :=
  numericU255 Numeric.ok_19_255_a4 Numeric.ok_19_255_a3 Numeric.ok_19_255_b4 Numeric.ok_19_255_b3

theorem spanE19V248 : Segment data19 dataPacked19 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean19_248)
  (single mean19_249))
  (join 250 1 1
  (single mean19_250)
  (single mean19_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean19_252)
  (single mean19_253))
  (join 254 1 1
  (single mean19_254)
  (single mean19_255))))

private theorem mean19_256 : core data19 dataPacked19 256 = true :=
  numericU256 Numeric.ok_19_256_a4 Numeric.ok_19_256_a3 Numeric.ok_19_256_b4 Numeric.ok_19_256_b3
private theorem mean19_257 : core data19 dataPacked19 257 = true :=
  numericU257 Numeric.ok_19_257_a4 Numeric.ok_19_257_a3 Numeric.ok_19_257_b4 Numeric.ok_19_257_b3
private theorem mean19_258 : core data19 dataPacked19 258 = true :=
  numericU258 Numeric.ok_19_258_a4 Numeric.ok_19_258_a3 Numeric.ok_19_258_b4 Numeric.ok_19_258_b3
private theorem mean19_259 : core data19 dataPacked19 259 = true :=
  numericU259 Numeric.ok_19_259_a4 Numeric.ok_19_259_a3 Numeric.ok_19_259_b4 Numeric.ok_19_259_b3
private theorem mean19_260 : core data19 dataPacked19 260 = true :=
  numericU260 Numeric.ok_19_260_a4 Numeric.ok_19_260_a3 Numeric.ok_19_260_b4 Numeric.ok_19_260_b3
private theorem mean19_261 : core data19 dataPacked19 261 = true :=
  numericU261 Numeric.ok_19_261_a4 Numeric.ok_19_261_a3 Numeric.ok_19_261_b4 Numeric.ok_19_261_b3
private theorem mean19_262 : core data19 dataPacked19 262 = true :=
  numericU262 Numeric.ok_19_262_a4 Numeric.ok_19_262_a3 Numeric.ok_19_262_b4 Numeric.ok_19_262_b3
private theorem mean19_263 : core data19 dataPacked19 263 = true :=
  numericU263 Numeric.ok_19_263_a4 Numeric.ok_19_263_a3 Numeric.ok_19_263_b4 Numeric.ok_19_263_b3

theorem spanE19V256 : Segment data19 dataPacked19 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean19_256)
  (single mean19_257))
  (join 258 1 1
  (single mean19_258)
  (single mean19_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean19_260)
  (single mean19_261))
  (join 262 1 1
  (single mean19_262)
  (single mean19_263))))

private theorem mean19_264 : core data19 dataPacked19 264 = true :=
  numericU264 Numeric.ok_19_264_a4 Numeric.ok_19_264_a3 Numeric.ok_19_264_b4 Numeric.ok_19_264_b3
private theorem mean19_265 : core data19 dataPacked19 265 = true :=
  numericU265 Numeric.ok_19_265_a4 Numeric.ok_19_265_a3 Numeric.ok_19_265_b4 Numeric.ok_19_265_b3
private theorem mean19_266 : core data19 dataPacked19 266 = true :=
  numericU266 Numeric.ok_19_266_a4 Numeric.ok_19_266_a3 Numeric.ok_19_266_b4 Numeric.ok_19_266_b3
private theorem mean19_267 : core data19 dataPacked19 267 = true :=
  numericU267 Numeric.ok_19_267_a4 Numeric.ok_19_267_a3 Numeric.ok_19_267_b4 Numeric.ok_19_267_b3
private theorem mean19_268 : core data19 dataPacked19 268 = true :=
  numericU268 Numeric.ok_19_268_a4 Numeric.ok_19_268_a3 Numeric.ok_19_268_b4 Numeric.ok_19_268_b3
private theorem mean19_269 : core data19 dataPacked19 269 = true :=
  numericU269 Numeric.ok_19_269_a4 Numeric.ok_19_269_a3 Numeric.ok_19_269_b4 Numeric.ok_19_269_b3
private theorem mean19_270 : core data19 dataPacked19 270 = true :=
  numericU270 Numeric.ok_19_270_a4 Numeric.ok_19_270_a3 Numeric.ok_19_270_b4 Numeric.ok_19_270_b3
private theorem mean19_271 : core data19 dataPacked19 271 = true :=
  numericU271 Numeric.ok_19_271_a4 Numeric.ok_19_271_a3 Numeric.ok_19_271_b4 Numeric.ok_19_271_b3

theorem spanE19V264 : Segment data19 dataPacked19 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean19_264)
  (single mean19_265))
  (join 266 1 1
  (single mean19_266)
  (single mean19_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean19_268)
  (single mean19_269))
  (join 270 1 1
  (single mean19_270)
  (single mean19_271))))

private theorem mean19_272 : core data19 dataPacked19 272 = true :=
  numericU272 Numeric.ok_19_272_a4 Numeric.ok_19_272_a3 Numeric.ok_19_272_b4 Numeric.ok_19_272_b3
private theorem mean19_273 : core data19 dataPacked19 273 = true :=
  numericU273 Numeric.ok_19_273_a4 Numeric.ok_19_273_a3 Numeric.ok_19_273_b4 Numeric.ok_19_273_b3
private theorem mean19_274 : core data19 dataPacked19 274 = true :=
  numericU274 Numeric.ok_19_274_a4 Numeric.ok_19_274_a3 Numeric.ok_19_274_b4 Numeric.ok_19_274_b3
private theorem mean19_275 : core data19 dataPacked19 275 = true :=
  numericU275 Numeric.ok_19_275_a4 Numeric.ok_19_275_a3 Numeric.ok_19_275_b4 Numeric.ok_19_275_b3
private theorem mean19_276 : core data19 dataPacked19 276 = true :=
  numericU276 Numeric.ok_19_276_a4 Numeric.ok_19_276_a3 Numeric.ok_19_276_b4 Numeric.ok_19_276_b3
private theorem mean19_277 : core data19 dataPacked19 277 = true :=
  numericU277 Numeric.ok_19_277_a4 Numeric.ok_19_277_a3 Numeric.ok_19_277_b4 Numeric.ok_19_277_b3
private theorem mean19_278 : core data19 dataPacked19 278 = true :=
  numericU278 Numeric.ok_19_278_a4 Numeric.ok_19_278_a3 Numeric.ok_19_278_b4 Numeric.ok_19_278_b3
private theorem mean19_279 : core data19 dataPacked19 279 = true :=
  numericU279 Numeric.ok_19_279_a4 Numeric.ok_19_279_a3 Numeric.ok_19_279_b4 Numeric.ok_19_279_b3

theorem spanE19V272 : Segment data19 dataPacked19 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean19_272)
  (single mean19_273))
  (join 274 1 1
  (single mean19_274)
  (single mean19_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean19_276)
  (single mean19_277))
  (join 278 1 1
  (single mean19_278)
  (single mean19_279))))

private theorem mean19_280 : core data19 dataPacked19 280 = true :=
  numericU280 Numeric.ok_19_280_a4 Numeric.ok_19_280_a3 Numeric.ok_19_280_b4 Numeric.ok_19_280_b3
private theorem mean19_281 : core data19 dataPacked19 281 = true :=
  numericU281 Numeric.ok_19_281_a4 Numeric.ok_19_281_a3 Numeric.ok_19_281_b4 Numeric.ok_19_281_b3
private theorem mean19_282 : core data19 dataPacked19 282 = true :=
  numericU282 Numeric.ok_19_282_a4 Numeric.ok_19_282_a3 Numeric.ok_19_282_b4 Numeric.ok_19_282_b3
private theorem mean19_283 : core data19 dataPacked19 283 = true :=
  numericU283 Numeric.ok_19_283_a4 Numeric.ok_19_283_a3 Numeric.ok_19_283_b4 Numeric.ok_19_283_b3
private theorem mean19_284 : core data19 dataPacked19 284 = true :=
  numericU284 Numeric.ok_19_284_a4 Numeric.ok_19_284_a3 Numeric.ok_19_284_b4 Numeric.ok_19_284_b3
private theorem mean19_285 : core data19 dataPacked19 285 = true :=
  numericU285 Numeric.ok_19_285_a4 Numeric.ok_19_285_a3 Numeric.ok_19_285_b4 Numeric.ok_19_285_b3
private theorem mean19_286 : core data19 dataPacked19 286 = true :=
  numericU286 Numeric.ok_19_286_a4 Numeric.ok_19_286_a3 Numeric.ok_19_286_b4 Numeric.ok_19_286_b3
private theorem mean19_287 : core data19 dataPacked19 287 = true :=
  numericU287 Numeric.ok_19_287_a4 Numeric.ok_19_287_a3 Numeric.ok_19_287_b4 Numeric.ok_19_287_b3

theorem spanE19V280 : Segment data19 dataPacked19 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean19_280)
  (single mean19_281))
  (join 282 1 1
  (single mean19_282)
  (single mean19_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean19_284)
  (single mean19_285))
  (join 286 1 1
  (single mean19_286)
  (single mean19_287))))

private theorem mean19_288 : core data19 dataPacked19 288 = true :=
  numericU288 Numeric.ok_19_288_a4 Numeric.ok_19_288_a3 Numeric.ok_19_288_b4 Numeric.ok_19_288_b3
private theorem mean19_289 : core data19 dataPacked19 289 = true :=
  numericU289 Numeric.ok_19_289_a4 Numeric.ok_19_289_a3 Numeric.ok_19_289_b4 Numeric.ok_19_289_b3
private theorem mean19_290 : core data19 dataPacked19 290 = true :=
  numericU290 Numeric.ok_19_290_a4 Numeric.ok_19_290_a3 Numeric.ok_19_290_b4 Numeric.ok_19_290_b3
private theorem mean19_291 : core data19 dataPacked19 291 = true :=
  numericU291 Numeric.ok_19_291_a4 Numeric.ok_19_291_a3 Numeric.ok_19_291_b4 Numeric.ok_19_291_b3
private theorem mean19_292 : core data19 dataPacked19 292 = true :=
  numericU292 Numeric.ok_19_292_a4 Numeric.ok_19_292_a3 Numeric.ok_19_292_b4 Numeric.ok_19_292_b3
private theorem mean19_293 : core data19 dataPacked19 293 = true :=
  numericU293 Numeric.ok_19_293_a4 Numeric.ok_19_293_a3 Numeric.ok_19_293_b4 Numeric.ok_19_293_b3
private theorem mean19_294 : core data19 dataPacked19 294 = true :=
  numericU294 Numeric.ok_19_294_a4 Numeric.ok_19_294_a3 Numeric.ok_19_294_b4 Numeric.ok_19_294_b3
private theorem mean19_295 : core data19 dataPacked19 295 = true :=
  numericU295 Numeric.ok_19_295_a4 Numeric.ok_19_295_a3 Numeric.ok_19_295_b4 Numeric.ok_19_295_b3

theorem spanE19V288 : Segment data19 dataPacked19 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean19_288)
  (single mean19_289))
  (join 290 1 1
  (single mean19_290)
  (single mean19_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean19_292)
  (single mean19_293))
  (join 294 1 1
  (single mean19_294)
  (single mean19_295))))

private theorem mean19_296 : core data19 dataPacked19 296 = true :=
  numericU296 Numeric.ok_19_296_a4 Numeric.ok_19_296_a3 Numeric.ok_19_296_b4 Numeric.ok_19_296_b3
private theorem mean19_297 : core data19 dataPacked19 297 = true :=
  numericU297 Numeric.ok_19_297_a4 Numeric.ok_19_297_a3 Numeric.ok_19_297_b4 Numeric.ok_19_297_b3
private theorem mean19_298 : core data19 dataPacked19 298 = true :=
  numericU298 Numeric.ok_19_298_a4 Numeric.ok_19_298_a3 Numeric.ok_19_298_b4 Numeric.ok_19_298_b3
private theorem mean19_299 : core data19 dataPacked19 299 = true :=
  numericU299 Numeric.ok_19_299_a4 Numeric.ok_19_299_a3 Numeric.ok_19_299_b4 Numeric.ok_19_299_b3
private theorem mean19_300 : core data19 dataPacked19 300 = true :=
  numericU300 Numeric.ok_19_300_a4 Numeric.ok_19_300_b4

theorem spanE19V296 : Segment data19 dataPacked19 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean19_296)
  (single mean19_297))
  (join 298 1 2
  (single mean19_298)
  (join 299 1 1
  (single mean19_299)
  (single mean19_300))))


end Reservations.Exterior.CertKernel.Ultra
