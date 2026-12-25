import Reservations.UltraData18
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E18V200
import Reservations.Numeric.E18V208
import Reservations.Numeric.E18V216
import Reservations.Numeric.E18V224
import Reservations.Numeric.E18V232
import Reservations.Numeric.E18V240
import Reservations.Numeric.E18V248
import Reservations.Numeric.E18V256
import Reservations.Numeric.E18V264
import Reservations.Numeric.E18V272
import Reservations.Numeric.E18V280
import Reservations.Numeric.E18V288
import Reservations.Numeric.E18V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean18_200 : core data18 dataPacked18 200 = true :=
  numericU200 Numeric.ok_18_200_a4 Numeric.ok_18_200_a3 Numeric.ok_18_200_b4 Numeric.ok_18_200_b3
private theorem mean18_201 : core data18 dataPacked18 201 = true :=
  numericU201 Numeric.ok_18_201_a4 Numeric.ok_18_201_a3 Numeric.ok_18_201_b4 Numeric.ok_18_201_b3
private theorem mean18_202 : core data18 dataPacked18 202 = true :=
  numericU202 Numeric.ok_18_202_a4 Numeric.ok_18_202_a3 Numeric.ok_18_202_b4 Numeric.ok_18_202_b3
private theorem mean18_203 : core data18 dataPacked18 203 = true :=
  numericU203 Numeric.ok_18_203_a4 Numeric.ok_18_203_a3 Numeric.ok_18_203_b4 Numeric.ok_18_203_b3
private theorem mean18_204 : core data18 dataPacked18 204 = true :=
  numericU204 Numeric.ok_18_204_a4 Numeric.ok_18_204_a3 Numeric.ok_18_204_b4 Numeric.ok_18_204_b3
private theorem mean18_205 : core data18 dataPacked18 205 = true :=
  numericU205 Numeric.ok_18_205_a4 Numeric.ok_18_205_a3 Numeric.ok_18_205_b4 Numeric.ok_18_205_b3
private theorem mean18_206 : core data18 dataPacked18 206 = true :=
  numericU206 Numeric.ok_18_206_a4 Numeric.ok_18_206_a3 Numeric.ok_18_206_b4 Numeric.ok_18_206_b3
private theorem mean18_207 : core data18 dataPacked18 207 = true :=
  numericU207 Numeric.ok_18_207_a4 Numeric.ok_18_207_a3 Numeric.ok_18_207_b4 Numeric.ok_18_207_b3

theorem spanE18V200 : Segment data18 dataPacked18 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean18_200)
  (single mean18_201))
  (join 202 1 1
  (single mean18_202)
  (single mean18_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean18_204)
  (single mean18_205))
  (join 206 1 1
  (single mean18_206)
  (single mean18_207))))

private theorem mean18_208 : core data18 dataPacked18 208 = true :=
  numericU208 Numeric.ok_18_208_a4 Numeric.ok_18_208_a3 Numeric.ok_18_208_b4 Numeric.ok_18_208_b3
private theorem mean18_209 : core data18 dataPacked18 209 = true :=
  numericU209 Numeric.ok_18_209_a4 Numeric.ok_18_209_a3 Numeric.ok_18_209_b4 Numeric.ok_18_209_b3
private theorem mean18_210 : core data18 dataPacked18 210 = true :=
  numericU210 Numeric.ok_18_210_a4 Numeric.ok_18_210_a3 Numeric.ok_18_210_b4 Numeric.ok_18_210_b3
private theorem mean18_211 : core data18 dataPacked18 211 = true :=
  numericU211 Numeric.ok_18_211_a4 Numeric.ok_18_211_a3 Numeric.ok_18_211_b4 Numeric.ok_18_211_b3
private theorem mean18_212 : core data18 dataPacked18 212 = true :=
  numericU212 Numeric.ok_18_212_a4 Numeric.ok_18_212_a3 Numeric.ok_18_212_b4 Numeric.ok_18_212_b3
private theorem mean18_213 : core data18 dataPacked18 213 = true :=
  numericU213 Numeric.ok_18_213_a4 Numeric.ok_18_213_a3 Numeric.ok_18_213_b4 Numeric.ok_18_213_b3
private theorem mean18_214 : core data18 dataPacked18 214 = true :=
  numericU214 Numeric.ok_18_214_a4 Numeric.ok_18_214_a3 Numeric.ok_18_214_b4 Numeric.ok_18_214_b3
private theorem mean18_215 : core data18 dataPacked18 215 = true :=
  numericU215 Numeric.ok_18_215_a4 Numeric.ok_18_215_a3 Numeric.ok_18_215_b4 Numeric.ok_18_215_b3

theorem spanE18V208 : Segment data18 dataPacked18 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean18_208)
  (single mean18_209))
  (join 210 1 1
  (single mean18_210)
  (single mean18_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean18_212)
  (single mean18_213))
  (join 214 1 1
  (single mean18_214)
  (single mean18_215))))

private theorem mean18_216 : core data18 dataPacked18 216 = true :=
  numericU216 Numeric.ok_18_216_a4 Numeric.ok_18_216_a3 Numeric.ok_18_216_b4 Numeric.ok_18_216_b3
private theorem mean18_217 : core data18 dataPacked18 217 = true :=
  numericU217 Numeric.ok_18_217_a4 Numeric.ok_18_217_a3 Numeric.ok_18_217_b4 Numeric.ok_18_217_b3
private theorem mean18_218 : core data18 dataPacked18 218 = true :=
  numericU218 Numeric.ok_18_218_a4 Numeric.ok_18_218_a3 Numeric.ok_18_218_b4 Numeric.ok_18_218_b3
private theorem mean18_219 : core data18 dataPacked18 219 = true :=
  numericU219 Numeric.ok_18_219_a4 Numeric.ok_18_219_a3 Numeric.ok_18_219_b4 Numeric.ok_18_219_b3
private theorem mean18_220 : core data18 dataPacked18 220 = true :=
  numericU220 Numeric.ok_18_220_a4 Numeric.ok_18_220_a3 Numeric.ok_18_220_b4 Numeric.ok_18_220_b3
private theorem mean18_221 : core data18 dataPacked18 221 = true :=
  numericU221 Numeric.ok_18_221_a4 Numeric.ok_18_221_a3 Numeric.ok_18_221_b4 Numeric.ok_18_221_b3
private theorem mean18_222 : core data18 dataPacked18 222 = true :=
  numericU222 Numeric.ok_18_222_a4 Numeric.ok_18_222_a3 Numeric.ok_18_222_b4 Numeric.ok_18_222_b3
private theorem mean18_223 : core data18 dataPacked18 223 = true :=
  numericU223 Numeric.ok_18_223_a4 Numeric.ok_18_223_a3 Numeric.ok_18_223_b4 Numeric.ok_18_223_b3

theorem spanE18V216 : Segment data18 dataPacked18 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean18_216)
  (single mean18_217))
  (join 218 1 1
  (single mean18_218)
  (single mean18_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean18_220)
  (single mean18_221))
  (join 222 1 1
  (single mean18_222)
  (single mean18_223))))

private theorem mean18_224 : core data18 dataPacked18 224 = true :=
  numericU224 Numeric.ok_18_224_a4 Numeric.ok_18_224_a3 Numeric.ok_18_224_b4 Numeric.ok_18_224_b3
private theorem mean18_225 : core data18 dataPacked18 225 = true :=
  numericU225 Numeric.ok_18_225_a4 Numeric.ok_18_225_a3 Numeric.ok_18_225_b4 Numeric.ok_18_225_b3
private theorem mean18_226 : core data18 dataPacked18 226 = true :=
  numericU226 Numeric.ok_18_226_a4 Numeric.ok_18_226_a3 Numeric.ok_18_226_b4 Numeric.ok_18_226_b3
private theorem mean18_227 : core data18 dataPacked18 227 = true :=
  numericU227 Numeric.ok_18_227_a4 Numeric.ok_18_227_a3 Numeric.ok_18_227_b4 Numeric.ok_18_227_b3
private theorem mean18_228 : core data18 dataPacked18 228 = true :=
  numericU228 Numeric.ok_18_228_a4 Numeric.ok_18_228_a3 Numeric.ok_18_228_b4 Numeric.ok_18_228_b3
private theorem mean18_229 : core data18 dataPacked18 229 = true :=
  numericU229 Numeric.ok_18_229_a4 Numeric.ok_18_229_a3 Numeric.ok_18_229_b4 Numeric.ok_18_229_b3
private theorem mean18_230 : core data18 dataPacked18 230 = true :=
  numericU230 Numeric.ok_18_230_a4 Numeric.ok_18_230_a3 Numeric.ok_18_230_b4 Numeric.ok_18_230_b3
private theorem mean18_231 : core data18 dataPacked18 231 = true :=
  numericU231 Numeric.ok_18_231_a4 Numeric.ok_18_231_a3 Numeric.ok_18_231_b4 Numeric.ok_18_231_b3

theorem spanE18V224 : Segment data18 dataPacked18 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean18_224)
  (single mean18_225))
  (join 226 1 1
  (single mean18_226)
  (single mean18_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean18_228)
  (single mean18_229))
  (join 230 1 1
  (single mean18_230)
  (single mean18_231))))

private theorem mean18_232 : core data18 dataPacked18 232 = true :=
  numericU232 Numeric.ok_18_232_a4 Numeric.ok_18_232_a3 Numeric.ok_18_232_b4 Numeric.ok_18_232_b3
private theorem mean18_233 : core data18 dataPacked18 233 = true :=
  numericU233 Numeric.ok_18_233_a4 Numeric.ok_18_233_a3 Numeric.ok_18_233_b4 Numeric.ok_18_233_b3
private theorem mean18_234 : core data18 dataPacked18 234 = true :=
  numericU234 Numeric.ok_18_234_a4 Numeric.ok_18_234_a3 Numeric.ok_18_234_b4 Numeric.ok_18_234_b3
private theorem mean18_235 : core data18 dataPacked18 235 = true :=
  numericU235 Numeric.ok_18_235_a4 Numeric.ok_18_235_a3 Numeric.ok_18_235_b4 Numeric.ok_18_235_b3
private theorem mean18_236 : core data18 dataPacked18 236 = true :=
  numericU236 Numeric.ok_18_236_a4 Numeric.ok_18_236_a3 Numeric.ok_18_236_b4 Numeric.ok_18_236_b3
private theorem mean18_237 : core data18 dataPacked18 237 = true :=
  numericU237 Numeric.ok_18_237_a4 Numeric.ok_18_237_a3 Numeric.ok_18_237_b4 Numeric.ok_18_237_b3
private theorem mean18_238 : core data18 dataPacked18 238 = true :=
  numericU238 Numeric.ok_18_238_a4 Numeric.ok_18_238_a3 Numeric.ok_18_238_b4 Numeric.ok_18_238_b3
private theorem mean18_239 : core data18 dataPacked18 239 = true :=
  numericU239 Numeric.ok_18_239_a4 Numeric.ok_18_239_a3 Numeric.ok_18_239_b4 Numeric.ok_18_239_b3

theorem spanE18V232 : Segment data18 dataPacked18 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean18_232)
  (single mean18_233))
  (join 234 1 1
  (single mean18_234)
  (single mean18_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean18_236)
  (single mean18_237))
  (join 238 1 1
  (single mean18_238)
  (single mean18_239))))

private theorem mean18_240 : core data18 dataPacked18 240 = true :=
  numericU240 Numeric.ok_18_240_a4 Numeric.ok_18_240_a3 Numeric.ok_18_240_b4 Numeric.ok_18_240_b3
private theorem mean18_241 : core data18 dataPacked18 241 = true :=
  numericU241 Numeric.ok_18_241_a4 Numeric.ok_18_241_a3 Numeric.ok_18_241_b4 Numeric.ok_18_241_b3
private theorem mean18_242 : core data18 dataPacked18 242 = true :=
  numericU242 Numeric.ok_18_242_a4 Numeric.ok_18_242_a3 Numeric.ok_18_242_b4 Numeric.ok_18_242_b3
private theorem mean18_243 : core data18 dataPacked18 243 = true :=
  numericU243 Numeric.ok_18_243_a4 Numeric.ok_18_243_a3 Numeric.ok_18_243_b4 Numeric.ok_18_243_b3
private theorem mean18_244 : core data18 dataPacked18 244 = true :=
  numericU244 Numeric.ok_18_244_a4 Numeric.ok_18_244_a3 Numeric.ok_18_244_b4 Numeric.ok_18_244_b3
private theorem mean18_245 : core data18 dataPacked18 245 = true :=
  numericU245 Numeric.ok_18_245_a4 Numeric.ok_18_245_a3 Numeric.ok_18_245_b4 Numeric.ok_18_245_b3
private theorem mean18_246 : core data18 dataPacked18 246 = true :=
  numericU246 Numeric.ok_18_246_a4 Numeric.ok_18_246_a3 Numeric.ok_18_246_b4 Numeric.ok_18_246_b3
private theorem mean18_247 : core data18 dataPacked18 247 = true :=
  numericU247 Numeric.ok_18_247_a4 Numeric.ok_18_247_a3 Numeric.ok_18_247_b4 Numeric.ok_18_247_b3

theorem spanE18V240 : Segment data18 dataPacked18 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean18_240)
  (single mean18_241))
  (join 242 1 1
  (single mean18_242)
  (single mean18_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean18_244)
  (single mean18_245))
  (join 246 1 1
  (single mean18_246)
  (single mean18_247))))

private theorem mean18_248 : core data18 dataPacked18 248 = true :=
  numericU248 Numeric.ok_18_248_a4 Numeric.ok_18_248_a3 Numeric.ok_18_248_b4 Numeric.ok_18_248_b3
private theorem mean18_249 : core data18 dataPacked18 249 = true :=
  numericU249 Numeric.ok_18_249_a4 Numeric.ok_18_249_a3 Numeric.ok_18_249_b4 Numeric.ok_18_249_b3
private theorem mean18_250 : core data18 dataPacked18 250 = true :=
  numericU250 Numeric.ok_18_250_a4 Numeric.ok_18_250_a3 Numeric.ok_18_250_b4 Numeric.ok_18_250_b3
private theorem mean18_251 : core data18 dataPacked18 251 = true :=
  numericU251 Numeric.ok_18_251_a4 Numeric.ok_18_251_a3 Numeric.ok_18_251_b4 Numeric.ok_18_251_b3
private theorem mean18_252 : core data18 dataPacked18 252 = true :=
  numericU252 Numeric.ok_18_252_a4 Numeric.ok_18_252_a3 Numeric.ok_18_252_b4 Numeric.ok_18_252_b3
private theorem mean18_253 : core data18 dataPacked18 253 = true :=
  numericU253 Numeric.ok_18_253_a4 Numeric.ok_18_253_a3 Numeric.ok_18_253_b4 Numeric.ok_18_253_b3
private theorem mean18_254 : core data18 dataPacked18 254 = true :=
  numericU254 Numeric.ok_18_254_a4 Numeric.ok_18_254_a3 Numeric.ok_18_254_b4 Numeric.ok_18_254_b3
private theorem mean18_255 : core data18 dataPacked18 255 = true :=
  numericU255 Numeric.ok_18_255_a4 Numeric.ok_18_255_a3 Numeric.ok_18_255_b4 Numeric.ok_18_255_b3

theorem spanE18V248 : Segment data18 dataPacked18 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean18_248)
  (single mean18_249))
  (join 250 1 1
  (single mean18_250)
  (single mean18_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean18_252)
  (single mean18_253))
  (join 254 1 1
  (single mean18_254)
  (single mean18_255))))

private theorem mean18_256 : core data18 dataPacked18 256 = true :=
  numericU256 Numeric.ok_18_256_a4 Numeric.ok_18_256_a3 Numeric.ok_18_256_b4 Numeric.ok_18_256_b3
private theorem mean18_257 : core data18 dataPacked18 257 = true :=
  numericU257 Numeric.ok_18_257_a4 Numeric.ok_18_257_a3 Numeric.ok_18_257_b4 Numeric.ok_18_257_b3
private theorem mean18_258 : core data18 dataPacked18 258 = true :=
  numericU258 Numeric.ok_18_258_a4 Numeric.ok_18_258_a3 Numeric.ok_18_258_b4 Numeric.ok_18_258_b3
private theorem mean18_259 : core data18 dataPacked18 259 = true :=
  numericU259 Numeric.ok_18_259_a4 Numeric.ok_18_259_a3 Numeric.ok_18_259_b4 Numeric.ok_18_259_b3
private theorem mean18_260 : core data18 dataPacked18 260 = true :=
  numericU260 Numeric.ok_18_260_a4 Numeric.ok_18_260_a3 Numeric.ok_18_260_b4 Numeric.ok_18_260_b3
private theorem mean18_261 : core data18 dataPacked18 261 = true :=
  numericU261 Numeric.ok_18_261_a4 Numeric.ok_18_261_a3 Numeric.ok_18_261_b4 Numeric.ok_18_261_b3
private theorem mean18_262 : core data18 dataPacked18 262 = true :=
  numericU262 Numeric.ok_18_262_a4 Numeric.ok_18_262_a3 Numeric.ok_18_262_b4 Numeric.ok_18_262_b3
private theorem mean18_263 : core data18 dataPacked18 263 = true :=
  numericU263 Numeric.ok_18_263_a4 Numeric.ok_18_263_a3 Numeric.ok_18_263_b4 Numeric.ok_18_263_b3

theorem spanE18V256 : Segment data18 dataPacked18 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean18_256)
  (single mean18_257))
  (join 258 1 1
  (single mean18_258)
  (single mean18_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean18_260)
  (single mean18_261))
  (join 262 1 1
  (single mean18_262)
  (single mean18_263))))

private theorem mean18_264 : core data18 dataPacked18 264 = true :=
  numericU264 Numeric.ok_18_264_a4 Numeric.ok_18_264_a3 Numeric.ok_18_264_b4 Numeric.ok_18_264_b3
private theorem mean18_265 : core data18 dataPacked18 265 = true :=
  numericU265 Numeric.ok_18_265_a4 Numeric.ok_18_265_a3 Numeric.ok_18_265_b4 Numeric.ok_18_265_b3
private theorem mean18_266 : core data18 dataPacked18 266 = true :=
  numericU266 Numeric.ok_18_266_a4 Numeric.ok_18_266_a3 Numeric.ok_18_266_b4 Numeric.ok_18_266_b3
private theorem mean18_267 : core data18 dataPacked18 267 = true :=
  numericU267 Numeric.ok_18_267_a4 Numeric.ok_18_267_a3 Numeric.ok_18_267_b4 Numeric.ok_18_267_b3
private theorem mean18_268 : core data18 dataPacked18 268 = true :=
  numericU268 Numeric.ok_18_268_a4 Numeric.ok_18_268_a3 Numeric.ok_18_268_b4 Numeric.ok_18_268_b3
private theorem mean18_269 : core data18 dataPacked18 269 = true :=
  numericU269 Numeric.ok_18_269_a4 Numeric.ok_18_269_a3 Numeric.ok_18_269_b4 Numeric.ok_18_269_b3
private theorem mean18_270 : core data18 dataPacked18 270 = true :=
  numericU270 Numeric.ok_18_270_a4 Numeric.ok_18_270_a3 Numeric.ok_18_270_b4 Numeric.ok_18_270_b3
private theorem mean18_271 : core data18 dataPacked18 271 = true :=
  numericU271 Numeric.ok_18_271_a4 Numeric.ok_18_271_a3 Numeric.ok_18_271_b4 Numeric.ok_18_271_b3

theorem spanE18V264 : Segment data18 dataPacked18 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean18_264)
  (single mean18_265))
  (join 266 1 1
  (single mean18_266)
  (single mean18_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean18_268)
  (single mean18_269))
  (join 270 1 1
  (single mean18_270)
  (single mean18_271))))

private theorem mean18_272 : core data18 dataPacked18 272 = true :=
  numericU272 Numeric.ok_18_272_a4 Numeric.ok_18_272_a3 Numeric.ok_18_272_b4 Numeric.ok_18_272_b3
private theorem mean18_273 : core data18 dataPacked18 273 = true :=
  numericU273 Numeric.ok_18_273_a4 Numeric.ok_18_273_a3 Numeric.ok_18_273_b4 Numeric.ok_18_273_b3
private theorem mean18_274 : core data18 dataPacked18 274 = true :=
  numericU274 Numeric.ok_18_274_a4 Numeric.ok_18_274_a3 Numeric.ok_18_274_b4 Numeric.ok_18_274_b3
private theorem mean18_275 : core data18 dataPacked18 275 = true :=
  numericU275 Numeric.ok_18_275_a4 Numeric.ok_18_275_a3 Numeric.ok_18_275_b4 Numeric.ok_18_275_b3
private theorem mean18_276 : core data18 dataPacked18 276 = true :=
  numericU276 Numeric.ok_18_276_a4 Numeric.ok_18_276_a3 Numeric.ok_18_276_b4 Numeric.ok_18_276_b3
private theorem mean18_277 : core data18 dataPacked18 277 = true :=
  numericU277 Numeric.ok_18_277_a4 Numeric.ok_18_277_a3 Numeric.ok_18_277_b4 Numeric.ok_18_277_b3
private theorem mean18_278 : core data18 dataPacked18 278 = true :=
  numericU278 Numeric.ok_18_278_a4 Numeric.ok_18_278_a3 Numeric.ok_18_278_b4 Numeric.ok_18_278_b3
private theorem mean18_279 : core data18 dataPacked18 279 = true :=
  numericU279 Numeric.ok_18_279_a4 Numeric.ok_18_279_a3 Numeric.ok_18_279_b4 Numeric.ok_18_279_b3

theorem spanE18V272 : Segment data18 dataPacked18 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean18_272)
  (single mean18_273))
  (join 274 1 1
  (single mean18_274)
  (single mean18_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean18_276)
  (single mean18_277))
  (join 278 1 1
  (single mean18_278)
  (single mean18_279))))

private theorem mean18_280 : core data18 dataPacked18 280 = true :=
  numericU280 Numeric.ok_18_280_a4 Numeric.ok_18_280_a3 Numeric.ok_18_280_b4 Numeric.ok_18_280_b3
private theorem mean18_281 : core data18 dataPacked18 281 = true :=
  numericU281 Numeric.ok_18_281_a4 Numeric.ok_18_281_a3 Numeric.ok_18_281_b4 Numeric.ok_18_281_b3
private theorem mean18_282 : core data18 dataPacked18 282 = true :=
  numericU282 Numeric.ok_18_282_a4 Numeric.ok_18_282_a3 Numeric.ok_18_282_b4 Numeric.ok_18_282_b3
private theorem mean18_283 : core data18 dataPacked18 283 = true :=
  numericU283 Numeric.ok_18_283_a4 Numeric.ok_18_283_a3 Numeric.ok_18_283_b4 Numeric.ok_18_283_b3
private theorem mean18_284 : core data18 dataPacked18 284 = true :=
  numericU284 Numeric.ok_18_284_a4 Numeric.ok_18_284_a3 Numeric.ok_18_284_b4 Numeric.ok_18_284_b3
private theorem mean18_285 : core data18 dataPacked18 285 = true :=
  numericU285 Numeric.ok_18_285_a4 Numeric.ok_18_285_a3 Numeric.ok_18_285_b4 Numeric.ok_18_285_b3
private theorem mean18_286 : core data18 dataPacked18 286 = true :=
  numericU286 Numeric.ok_18_286_a4 Numeric.ok_18_286_a3 Numeric.ok_18_286_b4 Numeric.ok_18_286_b3
private theorem mean18_287 : core data18 dataPacked18 287 = true :=
  numericU287 Numeric.ok_18_287_a4 Numeric.ok_18_287_a3 Numeric.ok_18_287_b4 Numeric.ok_18_287_b3

theorem spanE18V280 : Segment data18 dataPacked18 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean18_280)
  (single mean18_281))
  (join 282 1 1
  (single mean18_282)
  (single mean18_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean18_284)
  (single mean18_285))
  (join 286 1 1
  (single mean18_286)
  (single mean18_287))))

private theorem mean18_288 : core data18 dataPacked18 288 = true :=
  numericU288 Numeric.ok_18_288_a4 Numeric.ok_18_288_a3 Numeric.ok_18_288_b4 Numeric.ok_18_288_b3
private theorem mean18_289 : core data18 dataPacked18 289 = true :=
  numericU289 Numeric.ok_18_289_a4 Numeric.ok_18_289_a3 Numeric.ok_18_289_b4 Numeric.ok_18_289_b3
private theorem mean18_290 : core data18 dataPacked18 290 = true :=
  numericU290 Numeric.ok_18_290_a4 Numeric.ok_18_290_a3 Numeric.ok_18_290_b4 Numeric.ok_18_290_b3
private theorem mean18_291 : core data18 dataPacked18 291 = true :=
  numericU291 Numeric.ok_18_291_a4 Numeric.ok_18_291_a3 Numeric.ok_18_291_b4 Numeric.ok_18_291_b3
private theorem mean18_292 : core data18 dataPacked18 292 = true :=
  numericU292 Numeric.ok_18_292_a4 Numeric.ok_18_292_a3 Numeric.ok_18_292_b4 Numeric.ok_18_292_b3
private theorem mean18_293 : core data18 dataPacked18 293 = true :=
  numericU293 Numeric.ok_18_293_a4 Numeric.ok_18_293_a3 Numeric.ok_18_293_b4 Numeric.ok_18_293_b3
private theorem mean18_294 : core data18 dataPacked18 294 = true :=
  numericU294 Numeric.ok_18_294_a4 Numeric.ok_18_294_a3 Numeric.ok_18_294_b4 Numeric.ok_18_294_b3
private theorem mean18_295 : core data18 dataPacked18 295 = true :=
  numericU295 Numeric.ok_18_295_a4 Numeric.ok_18_295_a3 Numeric.ok_18_295_b4 Numeric.ok_18_295_b3

theorem spanE18V288 : Segment data18 dataPacked18 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean18_288)
  (single mean18_289))
  (join 290 1 1
  (single mean18_290)
  (single mean18_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean18_292)
  (single mean18_293))
  (join 294 1 1
  (single mean18_294)
  (single mean18_295))))

private theorem mean18_296 : core data18 dataPacked18 296 = true :=
  numericU296 Numeric.ok_18_296_a4 Numeric.ok_18_296_a3 Numeric.ok_18_296_b4 Numeric.ok_18_296_b3
private theorem mean18_297 : core data18 dataPacked18 297 = true :=
  numericU297 Numeric.ok_18_297_a4 Numeric.ok_18_297_a3 Numeric.ok_18_297_b4 Numeric.ok_18_297_b3
private theorem mean18_298 : core data18 dataPacked18 298 = true :=
  numericU298 Numeric.ok_18_298_a4 Numeric.ok_18_298_a3 Numeric.ok_18_298_b4 Numeric.ok_18_298_b3
private theorem mean18_299 : core data18 dataPacked18 299 = true :=
  numericU299 Numeric.ok_18_299_a4 Numeric.ok_18_299_a3 Numeric.ok_18_299_b4 Numeric.ok_18_299_b3
private theorem mean18_300 : core data18 dataPacked18 300 = true :=
  numericU300 Numeric.ok_18_300_a4 Numeric.ok_18_300_b4

theorem spanE18V296 : Segment data18 dataPacked18 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean18_296)
  (single mean18_297))
  (join 298 1 2
  (single mean18_298)
  (join 299 1 1
  (single mean18_299)
  (single mean18_300))))


end Reservations.Exterior.CertKernel.Ultra
