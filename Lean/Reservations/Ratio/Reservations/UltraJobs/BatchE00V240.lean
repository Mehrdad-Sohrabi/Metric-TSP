import Reservations.UltraData00
import Reservations.TestU240
import Reservations.Numeric.E00V240
import Reservations.Numeric.E00V248
import Reservations.Numeric.E00V256
import Reservations.Numeric.E00V264
import Reservations.Numeric.E00V272
import Reservations.Numeric.E00V280
import Reservations.Numeric.E00V288
import Reservations.Numeric.E00V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_240 : core data00 dataPacked00 240 = true :=
  numericU240 Numeric.ok_00_240_a4 Numeric.ok_00_240_a3 Numeric.ok_00_240_b4 Numeric.ok_00_240_b3
private theorem mean00_241 : core data00 dataPacked00 241 = true :=
  numericU241 Numeric.ok_00_241_a4 Numeric.ok_00_241_a3 Numeric.ok_00_241_b4 Numeric.ok_00_241_b3
private theorem mean00_242 : core data00 dataPacked00 242 = true :=
  numericU242 Numeric.ok_00_242_a4 Numeric.ok_00_242_a3 Numeric.ok_00_242_b4 Numeric.ok_00_242_b3
private theorem mean00_243 : core data00 dataPacked00 243 = true :=
  numericU243 Numeric.ok_00_243_a4 Numeric.ok_00_243_a3 Numeric.ok_00_243_b4 Numeric.ok_00_243_b3
private theorem mean00_244 : core data00 dataPacked00 244 = true :=
  numericU244 Numeric.ok_00_244_a4 Numeric.ok_00_244_a3 Numeric.ok_00_244_b4 Numeric.ok_00_244_b3
private theorem mean00_245 : core data00 dataPacked00 245 = true :=
  numericU245 Numeric.ok_00_245_a4 Numeric.ok_00_245_a3 Numeric.ok_00_245_b4 Numeric.ok_00_245_b3
private theorem mean00_246 : core data00 dataPacked00 246 = true :=
  numericU246 Numeric.ok_00_246_a4 Numeric.ok_00_246_a3 Numeric.ok_00_246_b4 Numeric.ok_00_246_b3
private theorem mean00_247 : core data00 dataPacked00 247 = true :=
  numericU247 Numeric.ok_00_247_a4 Numeric.ok_00_247_a3 Numeric.ok_00_247_b4 Numeric.ok_00_247_b3

theorem spanE00V240 : Segment data00 dataPacked00 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean00_240)
  (single mean00_241))
  (join 242 1 1
  (single mean00_242)
  (single mean00_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean00_244)
  (single mean00_245))
  (join 246 1 1
  (single mean00_246)
  (single mean00_247))))

private theorem mean00_248 : core data00 dataPacked00 248 = true :=
  numericU248 Numeric.ok_00_248_a4 Numeric.ok_00_248_a3 Numeric.ok_00_248_b4 Numeric.ok_00_248_b3
private theorem mean00_249 : core data00 dataPacked00 249 = true :=
  numericU249 Numeric.ok_00_249_a4 Numeric.ok_00_249_a3 Numeric.ok_00_249_b4 Numeric.ok_00_249_b3
private theorem mean00_250 : core data00 dataPacked00 250 = true :=
  numericU250 Numeric.ok_00_250_a4 Numeric.ok_00_250_a3 Numeric.ok_00_250_b4 Numeric.ok_00_250_b3
private theorem mean00_251 : core data00 dataPacked00 251 = true :=
  numericU251 Numeric.ok_00_251_a4 Numeric.ok_00_251_a3 Numeric.ok_00_251_b4 Numeric.ok_00_251_b3
private theorem mean00_252 : core data00 dataPacked00 252 = true :=
  numericU252 Numeric.ok_00_252_a4 Numeric.ok_00_252_a3 Numeric.ok_00_252_b4 Numeric.ok_00_252_b3
private theorem mean00_253 : core data00 dataPacked00 253 = true :=
  numericU253 Numeric.ok_00_253_a4 Numeric.ok_00_253_a3 Numeric.ok_00_253_b4 Numeric.ok_00_253_b3
private theorem mean00_254 : core data00 dataPacked00 254 = true :=
  numericU254 Numeric.ok_00_254_a4 Numeric.ok_00_254_a3 Numeric.ok_00_254_b4 Numeric.ok_00_254_b3
private theorem mean00_255 : core data00 dataPacked00 255 = true :=
  numericU255 Numeric.ok_00_255_a4 Numeric.ok_00_255_a3 Numeric.ok_00_255_b4 Numeric.ok_00_255_b3

theorem spanE00V248 : Segment data00 dataPacked00 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean00_248)
  (single mean00_249))
  (join 250 1 1
  (single mean00_250)
  (single mean00_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean00_252)
  (single mean00_253))
  (join 254 1 1
  (single mean00_254)
  (single mean00_255))))

private theorem mean00_256 : core data00 dataPacked00 256 = true :=
  numericU256 Numeric.ok_00_256_a4 Numeric.ok_00_256_a3 Numeric.ok_00_256_b4 Numeric.ok_00_256_b3
private theorem mean00_257 : core data00 dataPacked00 257 = true :=
  numericU257 Numeric.ok_00_257_a4 Numeric.ok_00_257_a3 Numeric.ok_00_257_b4 Numeric.ok_00_257_b3
private theorem mean00_258 : core data00 dataPacked00 258 = true :=
  numericU258 Numeric.ok_00_258_a4 Numeric.ok_00_258_a3 Numeric.ok_00_258_b4 Numeric.ok_00_258_b3
private theorem mean00_259 : core data00 dataPacked00 259 = true :=
  numericU259 Numeric.ok_00_259_a4 Numeric.ok_00_259_a3 Numeric.ok_00_259_b4 Numeric.ok_00_259_b3
private theorem mean00_260 : core data00 dataPacked00 260 = true :=
  numericU260 Numeric.ok_00_260_a4 Numeric.ok_00_260_a3 Numeric.ok_00_260_b4 Numeric.ok_00_260_b3
private theorem mean00_261 : core data00 dataPacked00 261 = true :=
  numericU261 Numeric.ok_00_261_a4 Numeric.ok_00_261_a3 Numeric.ok_00_261_b4 Numeric.ok_00_261_b3
private theorem mean00_262 : core data00 dataPacked00 262 = true :=
  numericU262 Numeric.ok_00_262_a4 Numeric.ok_00_262_a3 Numeric.ok_00_262_b4 Numeric.ok_00_262_b3
private theorem mean00_263 : core data00 dataPacked00 263 = true :=
  numericU263 Numeric.ok_00_263_a4 Numeric.ok_00_263_a3 Numeric.ok_00_263_b4 Numeric.ok_00_263_b3

theorem spanE00V256 : Segment data00 dataPacked00 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean00_256)
  (single mean00_257))
  (join 258 1 1
  (single mean00_258)
  (single mean00_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean00_260)
  (single mean00_261))
  (join 262 1 1
  (single mean00_262)
  (single mean00_263))))

private theorem mean00_264 : core data00 dataPacked00 264 = true :=
  numericU264 Numeric.ok_00_264_a4 Numeric.ok_00_264_a3 Numeric.ok_00_264_b4 Numeric.ok_00_264_b3
private theorem mean00_265 : core data00 dataPacked00 265 = true :=
  numericU265 Numeric.ok_00_265_a4 Numeric.ok_00_265_a3 Numeric.ok_00_265_b4 Numeric.ok_00_265_b3
private theorem mean00_266 : core data00 dataPacked00 266 = true :=
  numericU266 Numeric.ok_00_266_a4 Numeric.ok_00_266_a3 Numeric.ok_00_266_b4 Numeric.ok_00_266_b3
private theorem mean00_267 : core data00 dataPacked00 267 = true :=
  numericU267 Numeric.ok_00_267_a4 Numeric.ok_00_267_a3 Numeric.ok_00_267_b4 Numeric.ok_00_267_b3
private theorem mean00_268 : core data00 dataPacked00 268 = true :=
  numericU268 Numeric.ok_00_268_a4 Numeric.ok_00_268_a3 Numeric.ok_00_268_b4 Numeric.ok_00_268_b3
private theorem mean00_269 : core data00 dataPacked00 269 = true :=
  numericU269 Numeric.ok_00_269_a4 Numeric.ok_00_269_a3 Numeric.ok_00_269_b4 Numeric.ok_00_269_b3
private theorem mean00_270 : core data00 dataPacked00 270 = true :=
  numericU270 Numeric.ok_00_270_a4 Numeric.ok_00_270_a3 Numeric.ok_00_270_b4 Numeric.ok_00_270_b3
private theorem mean00_271 : core data00 dataPacked00 271 = true :=
  numericU271 Numeric.ok_00_271_a4 Numeric.ok_00_271_a3 Numeric.ok_00_271_b4 Numeric.ok_00_271_b3

theorem spanE00V264 : Segment data00 dataPacked00 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean00_264)
  (single mean00_265))
  (join 266 1 1
  (single mean00_266)
  (single mean00_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean00_268)
  (single mean00_269))
  (join 270 1 1
  (single mean00_270)
  (single mean00_271))))

private theorem mean00_272 : core data00 dataPacked00 272 = true :=
  numericU272 Numeric.ok_00_272_a4 Numeric.ok_00_272_a3 Numeric.ok_00_272_b4 Numeric.ok_00_272_b3
private theorem mean00_273 : core data00 dataPacked00 273 = true :=
  numericU273 Numeric.ok_00_273_a4 Numeric.ok_00_273_a3 Numeric.ok_00_273_b4 Numeric.ok_00_273_b3
private theorem mean00_274 : core data00 dataPacked00 274 = true :=
  numericU274 Numeric.ok_00_274_a4 Numeric.ok_00_274_a3 Numeric.ok_00_274_b4 Numeric.ok_00_274_b3
private theorem mean00_275 : core data00 dataPacked00 275 = true :=
  numericU275 Numeric.ok_00_275_a4 Numeric.ok_00_275_a3 Numeric.ok_00_275_b4 Numeric.ok_00_275_b3
private theorem mean00_276 : core data00 dataPacked00 276 = true :=
  numericU276 Numeric.ok_00_276_a4 Numeric.ok_00_276_a3 Numeric.ok_00_276_b4 Numeric.ok_00_276_b3
private theorem mean00_277 : core data00 dataPacked00 277 = true :=
  numericU277 Numeric.ok_00_277_a4 Numeric.ok_00_277_a3 Numeric.ok_00_277_b4 Numeric.ok_00_277_b3
private theorem mean00_278 : core data00 dataPacked00 278 = true :=
  numericU278 Numeric.ok_00_278_a4 Numeric.ok_00_278_a3 Numeric.ok_00_278_b4 Numeric.ok_00_278_b3
private theorem mean00_279 : core data00 dataPacked00 279 = true :=
  numericU279 Numeric.ok_00_279_a4 Numeric.ok_00_279_a3 Numeric.ok_00_279_b4 Numeric.ok_00_279_b3

theorem spanE00V272 : Segment data00 dataPacked00 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean00_272)
  (single mean00_273))
  (join 274 1 1
  (single mean00_274)
  (single mean00_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean00_276)
  (single mean00_277))
  (join 278 1 1
  (single mean00_278)
  (single mean00_279))))

private theorem mean00_280 : core data00 dataPacked00 280 = true :=
  numericU280 Numeric.ok_00_280_a4 Numeric.ok_00_280_a3 Numeric.ok_00_280_b4 Numeric.ok_00_280_b3
private theorem mean00_281 : core data00 dataPacked00 281 = true :=
  numericU281 Numeric.ok_00_281_a4 Numeric.ok_00_281_a3 Numeric.ok_00_281_b4 Numeric.ok_00_281_b3
private theorem mean00_282 : core data00 dataPacked00 282 = true :=
  numericU282 Numeric.ok_00_282_a4 Numeric.ok_00_282_a3 Numeric.ok_00_282_b4 Numeric.ok_00_282_b3
private theorem mean00_283 : core data00 dataPacked00 283 = true :=
  numericU283 Numeric.ok_00_283_a4 Numeric.ok_00_283_a3 Numeric.ok_00_283_b4 Numeric.ok_00_283_b3
private theorem mean00_284 : core data00 dataPacked00 284 = true :=
  numericU284 Numeric.ok_00_284_a4 Numeric.ok_00_284_a3 Numeric.ok_00_284_b4 Numeric.ok_00_284_b3
private theorem mean00_285 : core data00 dataPacked00 285 = true :=
  numericU285 Numeric.ok_00_285_a4 Numeric.ok_00_285_a3 Numeric.ok_00_285_b4 Numeric.ok_00_285_b3
private theorem mean00_286 : core data00 dataPacked00 286 = true :=
  numericU286 Numeric.ok_00_286_a4 Numeric.ok_00_286_a3 Numeric.ok_00_286_b4 Numeric.ok_00_286_b3
private theorem mean00_287 : core data00 dataPacked00 287 = true :=
  numericU287 Numeric.ok_00_287_a4 Numeric.ok_00_287_a3 Numeric.ok_00_287_b4 Numeric.ok_00_287_b3

theorem spanE00V280 : Segment data00 dataPacked00 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean00_280)
  (single mean00_281))
  (join 282 1 1
  (single mean00_282)
  (single mean00_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean00_284)
  (single mean00_285))
  (join 286 1 1
  (single mean00_286)
  (single mean00_287))))

private theorem mean00_288 : core data00 dataPacked00 288 = true :=
  numericU288 Numeric.ok_00_288_a4 Numeric.ok_00_288_a3 Numeric.ok_00_288_b4 Numeric.ok_00_288_b3
private theorem mean00_289 : core data00 dataPacked00 289 = true :=
  numericU289 Numeric.ok_00_289_a4 Numeric.ok_00_289_a3 Numeric.ok_00_289_b4 Numeric.ok_00_289_b3
private theorem mean00_290 : core data00 dataPacked00 290 = true :=
  numericU290 Numeric.ok_00_290_a4 Numeric.ok_00_290_a3 Numeric.ok_00_290_b4 Numeric.ok_00_290_b3
private theorem mean00_291 : core data00 dataPacked00 291 = true :=
  numericU291 Numeric.ok_00_291_a4 Numeric.ok_00_291_a3 Numeric.ok_00_291_b4 Numeric.ok_00_291_b3
private theorem mean00_292 : core data00 dataPacked00 292 = true :=
  numericU292 Numeric.ok_00_292_a4 Numeric.ok_00_292_a3 Numeric.ok_00_292_b4 Numeric.ok_00_292_b3
private theorem mean00_293 : core data00 dataPacked00 293 = true :=
  numericU293 Numeric.ok_00_293_a4 Numeric.ok_00_293_a3 Numeric.ok_00_293_b4 Numeric.ok_00_293_b3
private theorem mean00_294 : core data00 dataPacked00 294 = true :=
  numericU294 Numeric.ok_00_294_a4 Numeric.ok_00_294_a3 Numeric.ok_00_294_b4 Numeric.ok_00_294_b3
private theorem mean00_295 : core data00 dataPacked00 295 = true :=
  numericU295 Numeric.ok_00_295_a4 Numeric.ok_00_295_a3 Numeric.ok_00_295_b4 Numeric.ok_00_295_b3

theorem spanE00V288 : Segment data00 dataPacked00 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean00_288)
  (single mean00_289))
  (join 290 1 1
  (single mean00_290)
  (single mean00_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean00_292)
  (single mean00_293))
  (join 294 1 1
  (single mean00_294)
  (single mean00_295))))

private theorem mean00_296 : core data00 dataPacked00 296 = true :=
  numericU296 Numeric.ok_00_296_a4 Numeric.ok_00_296_a3 Numeric.ok_00_296_b4 Numeric.ok_00_296_b3
private theorem mean00_297 : core data00 dataPacked00 297 = true :=
  numericU297 Numeric.ok_00_297_a4 Numeric.ok_00_297_a3 Numeric.ok_00_297_b4 Numeric.ok_00_297_b3
private theorem mean00_298 : core data00 dataPacked00 298 = true :=
  numericU298 Numeric.ok_00_298_a4 Numeric.ok_00_298_a3 Numeric.ok_00_298_b4 Numeric.ok_00_298_b3
private theorem mean00_299 : core data00 dataPacked00 299 = true :=
  numericU299 Numeric.ok_00_299_a4 Numeric.ok_00_299_a3 Numeric.ok_00_299_b4 Numeric.ok_00_299_b3
private theorem mean00_300 : core data00 dataPacked00 300 = true :=
  numericU300 Numeric.ok_00_300_a4 Numeric.ok_00_300_b4

theorem spanE00V296 : Segment data00 dataPacked00 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean00_296)
  (single mean00_297))
  (join 298 1 2
  (single mean00_298)
  (join 299 1 1
  (single mean00_299)
  (single mean00_300))))


end Reservations.Exterior.CertKernel.Ultra
