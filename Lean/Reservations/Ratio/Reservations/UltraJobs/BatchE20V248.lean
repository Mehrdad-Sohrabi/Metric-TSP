import Reservations.UltraData20
import Reservations.TestU240
import Reservations.Numeric.E20V248
import Reservations.Numeric.E20V256
import Reservations.Numeric.E20V264
import Reservations.Numeric.E20V272
import Reservations.Numeric.E20V280
import Reservations.Numeric.E20V288
import Reservations.Numeric.E20V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean20_248 : core data20 dataPacked20 248 = true :=
  numericU248 Numeric.ok_20_248_a4 Numeric.ok_20_248_a3 Numeric.ok_20_248_b4 Numeric.ok_20_248_b3
private theorem mean20_249 : core data20 dataPacked20 249 = true :=
  numericU249 Numeric.ok_20_249_a4 Numeric.ok_20_249_a3 Numeric.ok_20_249_b4 Numeric.ok_20_249_b3
private theorem mean20_250 : core data20 dataPacked20 250 = true :=
  numericU250 Numeric.ok_20_250_a4 Numeric.ok_20_250_a3 Numeric.ok_20_250_b4 Numeric.ok_20_250_b3
private theorem mean20_251 : core data20 dataPacked20 251 = true :=
  numericU251 Numeric.ok_20_251_a4 Numeric.ok_20_251_a3 Numeric.ok_20_251_b4 Numeric.ok_20_251_b3
private theorem mean20_252 : core data20 dataPacked20 252 = true :=
  numericU252 Numeric.ok_20_252_a4 Numeric.ok_20_252_a3 Numeric.ok_20_252_b4 Numeric.ok_20_252_b3
private theorem mean20_253 : core data20 dataPacked20 253 = true :=
  numericU253 Numeric.ok_20_253_a4 Numeric.ok_20_253_a3 Numeric.ok_20_253_b4 Numeric.ok_20_253_b3
private theorem mean20_254 : core data20 dataPacked20 254 = true :=
  numericU254 Numeric.ok_20_254_a4 Numeric.ok_20_254_a3 Numeric.ok_20_254_b4 Numeric.ok_20_254_b3
private theorem mean20_255 : core data20 dataPacked20 255 = true :=
  numericU255 Numeric.ok_20_255_a4 Numeric.ok_20_255_a3 Numeric.ok_20_255_b4 Numeric.ok_20_255_b3

theorem spanE20V248 : Segment data20 dataPacked20 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean20_248)
  (single mean20_249))
  (join 250 1 1
  (single mean20_250)
  (single mean20_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean20_252)
  (single mean20_253))
  (join 254 1 1
  (single mean20_254)
  (single mean20_255))))

private theorem mean20_256 : core data20 dataPacked20 256 = true :=
  numericU256 Numeric.ok_20_256_a4 Numeric.ok_20_256_a3 Numeric.ok_20_256_b4 Numeric.ok_20_256_b3
private theorem mean20_257 : core data20 dataPacked20 257 = true :=
  numericU257 Numeric.ok_20_257_a4 Numeric.ok_20_257_a3 Numeric.ok_20_257_b4 Numeric.ok_20_257_b3
private theorem mean20_258 : core data20 dataPacked20 258 = true :=
  numericU258 Numeric.ok_20_258_a4 Numeric.ok_20_258_a3 Numeric.ok_20_258_b4 Numeric.ok_20_258_b3
private theorem mean20_259 : core data20 dataPacked20 259 = true :=
  numericU259 Numeric.ok_20_259_a4 Numeric.ok_20_259_a3 Numeric.ok_20_259_b4 Numeric.ok_20_259_b3
private theorem mean20_260 : core data20 dataPacked20 260 = true :=
  numericU260 Numeric.ok_20_260_a4 Numeric.ok_20_260_a3 Numeric.ok_20_260_b4 Numeric.ok_20_260_b3
private theorem mean20_261 : core data20 dataPacked20 261 = true :=
  numericU261 Numeric.ok_20_261_a4 Numeric.ok_20_261_a3 Numeric.ok_20_261_b4 Numeric.ok_20_261_b3
private theorem mean20_262 : core data20 dataPacked20 262 = true :=
  numericU262 Numeric.ok_20_262_a4 Numeric.ok_20_262_a3 Numeric.ok_20_262_b4 Numeric.ok_20_262_b3
private theorem mean20_263 : core data20 dataPacked20 263 = true :=
  numericU263 Numeric.ok_20_263_a4 Numeric.ok_20_263_a3 Numeric.ok_20_263_b4 Numeric.ok_20_263_b3

theorem spanE20V256 : Segment data20 dataPacked20 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean20_256)
  (single mean20_257))
  (join 258 1 1
  (single mean20_258)
  (single mean20_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean20_260)
  (single mean20_261))
  (join 262 1 1
  (single mean20_262)
  (single mean20_263))))

private theorem mean20_264 : core data20 dataPacked20 264 = true :=
  numericU264 Numeric.ok_20_264_a4 Numeric.ok_20_264_a3 Numeric.ok_20_264_b4 Numeric.ok_20_264_b3
private theorem mean20_265 : core data20 dataPacked20 265 = true :=
  numericU265 Numeric.ok_20_265_a4 Numeric.ok_20_265_a3 Numeric.ok_20_265_b4 Numeric.ok_20_265_b3
private theorem mean20_266 : core data20 dataPacked20 266 = true :=
  numericU266 Numeric.ok_20_266_a4 Numeric.ok_20_266_a3 Numeric.ok_20_266_b4 Numeric.ok_20_266_b3
private theorem mean20_267 : core data20 dataPacked20 267 = true :=
  numericU267 Numeric.ok_20_267_a4 Numeric.ok_20_267_a3 Numeric.ok_20_267_b4 Numeric.ok_20_267_b3
private theorem mean20_268 : core data20 dataPacked20 268 = true :=
  numericU268 Numeric.ok_20_268_a4 Numeric.ok_20_268_a3 Numeric.ok_20_268_b4 Numeric.ok_20_268_b3
private theorem mean20_269 : core data20 dataPacked20 269 = true :=
  numericU269 Numeric.ok_20_269_a4 Numeric.ok_20_269_a3 Numeric.ok_20_269_b4 Numeric.ok_20_269_b3
private theorem mean20_270 : core data20 dataPacked20 270 = true :=
  numericU270 Numeric.ok_20_270_a4 Numeric.ok_20_270_a3 Numeric.ok_20_270_b4 Numeric.ok_20_270_b3
private theorem mean20_271 : core data20 dataPacked20 271 = true :=
  numericU271 Numeric.ok_20_271_a4 Numeric.ok_20_271_a3 Numeric.ok_20_271_b4 Numeric.ok_20_271_b3

theorem spanE20V264 : Segment data20 dataPacked20 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean20_264)
  (single mean20_265))
  (join 266 1 1
  (single mean20_266)
  (single mean20_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean20_268)
  (single mean20_269))
  (join 270 1 1
  (single mean20_270)
  (single mean20_271))))

private theorem mean20_272 : core data20 dataPacked20 272 = true :=
  numericU272 Numeric.ok_20_272_a4 Numeric.ok_20_272_a3 Numeric.ok_20_272_b4 Numeric.ok_20_272_b3
private theorem mean20_273 : core data20 dataPacked20 273 = true :=
  numericU273 Numeric.ok_20_273_a4 Numeric.ok_20_273_a3 Numeric.ok_20_273_b4 Numeric.ok_20_273_b3
private theorem mean20_274 : core data20 dataPacked20 274 = true :=
  numericU274 Numeric.ok_20_274_a4 Numeric.ok_20_274_a3 Numeric.ok_20_274_b4 Numeric.ok_20_274_b3
private theorem mean20_275 : core data20 dataPacked20 275 = true :=
  numericU275 Numeric.ok_20_275_a4 Numeric.ok_20_275_a3 Numeric.ok_20_275_b4 Numeric.ok_20_275_b3
private theorem mean20_276 : core data20 dataPacked20 276 = true :=
  numericU276 Numeric.ok_20_276_a4 Numeric.ok_20_276_a3 Numeric.ok_20_276_b4 Numeric.ok_20_276_b3
private theorem mean20_277 : core data20 dataPacked20 277 = true :=
  numericU277 Numeric.ok_20_277_a4 Numeric.ok_20_277_a3 Numeric.ok_20_277_b4 Numeric.ok_20_277_b3
private theorem mean20_278 : core data20 dataPacked20 278 = true :=
  numericU278 Numeric.ok_20_278_a4 Numeric.ok_20_278_a3 Numeric.ok_20_278_b4 Numeric.ok_20_278_b3
private theorem mean20_279 : core data20 dataPacked20 279 = true :=
  numericU279 Numeric.ok_20_279_a4 Numeric.ok_20_279_a3 Numeric.ok_20_279_b4 Numeric.ok_20_279_b3

theorem spanE20V272 : Segment data20 dataPacked20 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean20_272)
  (single mean20_273))
  (join 274 1 1
  (single mean20_274)
  (single mean20_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean20_276)
  (single mean20_277))
  (join 278 1 1
  (single mean20_278)
  (single mean20_279))))

private theorem mean20_280 : core data20 dataPacked20 280 = true :=
  numericU280 Numeric.ok_20_280_a4 Numeric.ok_20_280_a3 Numeric.ok_20_280_b4 Numeric.ok_20_280_b3
private theorem mean20_281 : core data20 dataPacked20 281 = true :=
  numericU281 Numeric.ok_20_281_a4 Numeric.ok_20_281_a3 Numeric.ok_20_281_b4 Numeric.ok_20_281_b3
private theorem mean20_282 : core data20 dataPacked20 282 = true :=
  numericU282 Numeric.ok_20_282_a4 Numeric.ok_20_282_a3 Numeric.ok_20_282_b4 Numeric.ok_20_282_b3
private theorem mean20_283 : core data20 dataPacked20 283 = true :=
  numericU283 Numeric.ok_20_283_a4 Numeric.ok_20_283_a3 Numeric.ok_20_283_b4 Numeric.ok_20_283_b3
private theorem mean20_284 : core data20 dataPacked20 284 = true :=
  numericU284 Numeric.ok_20_284_a4 Numeric.ok_20_284_a3 Numeric.ok_20_284_b4 Numeric.ok_20_284_b3
private theorem mean20_285 : core data20 dataPacked20 285 = true :=
  numericU285 Numeric.ok_20_285_a4 Numeric.ok_20_285_a3 Numeric.ok_20_285_b4 Numeric.ok_20_285_b3
private theorem mean20_286 : core data20 dataPacked20 286 = true :=
  numericU286 Numeric.ok_20_286_a4 Numeric.ok_20_286_a3 Numeric.ok_20_286_b4 Numeric.ok_20_286_b3
private theorem mean20_287 : core data20 dataPacked20 287 = true :=
  numericU287 Numeric.ok_20_287_a4 Numeric.ok_20_287_a3 Numeric.ok_20_287_b4 Numeric.ok_20_287_b3

theorem spanE20V280 : Segment data20 dataPacked20 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean20_280)
  (single mean20_281))
  (join 282 1 1
  (single mean20_282)
  (single mean20_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean20_284)
  (single mean20_285))
  (join 286 1 1
  (single mean20_286)
  (single mean20_287))))

private theorem mean20_288 : core data20 dataPacked20 288 = true :=
  numericU288 Numeric.ok_20_288_a4 Numeric.ok_20_288_a3 Numeric.ok_20_288_b4 Numeric.ok_20_288_b3
private theorem mean20_289 : core data20 dataPacked20 289 = true :=
  numericU289 Numeric.ok_20_289_a4 Numeric.ok_20_289_a3 Numeric.ok_20_289_b4 Numeric.ok_20_289_b3
private theorem mean20_290 : core data20 dataPacked20 290 = true :=
  numericU290 Numeric.ok_20_290_a4 Numeric.ok_20_290_a3 Numeric.ok_20_290_b4 Numeric.ok_20_290_b3
private theorem mean20_291 : core data20 dataPacked20 291 = true :=
  numericU291 Numeric.ok_20_291_a4 Numeric.ok_20_291_a3 Numeric.ok_20_291_b4 Numeric.ok_20_291_b3
private theorem mean20_292 : core data20 dataPacked20 292 = true :=
  numericU292 Numeric.ok_20_292_a4 Numeric.ok_20_292_a3 Numeric.ok_20_292_b4 Numeric.ok_20_292_b3
private theorem mean20_293 : core data20 dataPacked20 293 = true :=
  numericU293 Numeric.ok_20_293_a4 Numeric.ok_20_293_a3 Numeric.ok_20_293_b4 Numeric.ok_20_293_b3
private theorem mean20_294 : core data20 dataPacked20 294 = true :=
  numericU294 Numeric.ok_20_294_a4 Numeric.ok_20_294_a3 Numeric.ok_20_294_b4 Numeric.ok_20_294_b3
private theorem mean20_295 : core data20 dataPacked20 295 = true :=
  numericU295 Numeric.ok_20_295_a4 Numeric.ok_20_295_a3 Numeric.ok_20_295_b4 Numeric.ok_20_295_b3

theorem spanE20V288 : Segment data20 dataPacked20 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean20_288)
  (single mean20_289))
  (join 290 1 1
  (single mean20_290)
  (single mean20_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean20_292)
  (single mean20_293))
  (join 294 1 1
  (single mean20_294)
  (single mean20_295))))

private theorem mean20_296 : core data20 dataPacked20 296 = true :=
  numericU296 Numeric.ok_20_296_a4 Numeric.ok_20_296_a3 Numeric.ok_20_296_b4 Numeric.ok_20_296_b3
private theorem mean20_297 : core data20 dataPacked20 297 = true :=
  numericU297 Numeric.ok_20_297_a4 Numeric.ok_20_297_a3 Numeric.ok_20_297_b4 Numeric.ok_20_297_b3
private theorem mean20_298 : core data20 dataPacked20 298 = true :=
  numericU298 Numeric.ok_20_298_a4 Numeric.ok_20_298_a3 Numeric.ok_20_298_b4 Numeric.ok_20_298_b3
private theorem mean20_299 : core data20 dataPacked20 299 = true :=
  numericU299 Numeric.ok_20_299_a4 Numeric.ok_20_299_a3 Numeric.ok_20_299_b4 Numeric.ok_20_299_b3
private theorem mean20_300 : core data20 dataPacked20 300 = true :=
  numericU300 Numeric.ok_20_300_a4 Numeric.ok_20_300_b4

theorem spanE20V296 : Segment data20 dataPacked20 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean20_296)
  (single mean20_297))
  (join 298 1 2
  (single mean20_298)
  (join 299 1 1
  (single mean20_299)
  (single mean20_300))))


end Reservations.Exterior.CertKernel.Ultra
