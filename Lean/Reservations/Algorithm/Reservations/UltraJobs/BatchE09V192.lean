import Reservations.UltraData09
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E09V192
import Reservations.Numeric.E09V200
import Reservations.Numeric.E09V208
import Reservations.Numeric.E09V216
import Reservations.Numeric.E09V224
import Reservations.Numeric.E09V232
import Reservations.Numeric.E09V240
import Reservations.Numeric.E09V248
import Reservations.Numeric.E09V256
import Reservations.Numeric.E09V264
import Reservations.Numeric.E09V272
import Reservations.Numeric.E09V280
import Reservations.Numeric.E09V288
import Reservations.Numeric.E09V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean09_192 : core data09 dataPacked09 192 = true :=
  numericU192 Numeric.ok_09_192_a4 Numeric.ok_09_192_a3 Numeric.ok_09_192_a2 Numeric.ok_09_192_b4 Numeric.ok_09_192_b3 Numeric.ok_09_192_b2
private theorem mean09_193 : core data09 dataPacked09 193 = true :=
  numericU193 Numeric.ok_09_193_a4 Numeric.ok_09_193_a3 Numeric.ok_09_193_a2 Numeric.ok_09_193_b4 Numeric.ok_09_193_b3 Numeric.ok_09_193_b2
private theorem mean09_194 : core data09 dataPacked09 194 = true :=
  numericU194 Numeric.ok_09_194_a4 Numeric.ok_09_194_a3 Numeric.ok_09_194_a2 Numeric.ok_09_194_b4 Numeric.ok_09_194_b3 Numeric.ok_09_194_b2
private theorem mean09_195 : core data09 dataPacked09 195 = true :=
  numericU195 Numeric.ok_09_195_a4 Numeric.ok_09_195_a3 Numeric.ok_09_195_a2 Numeric.ok_09_195_b4 Numeric.ok_09_195_b3 Numeric.ok_09_195_b2
private theorem mean09_196 : core data09 dataPacked09 196 = true :=
  numericU196 Numeric.ok_09_196_a4 Numeric.ok_09_196_a3 Numeric.ok_09_196_a2 Numeric.ok_09_196_b4 Numeric.ok_09_196_b3 Numeric.ok_09_196_b2
private theorem mean09_197 : core data09 dataPacked09 197 = true :=
  numericU197 Numeric.ok_09_197_a4 Numeric.ok_09_197_a3 Numeric.ok_09_197_a2 Numeric.ok_09_197_b4 Numeric.ok_09_197_b3 Numeric.ok_09_197_b2
private theorem mean09_198 : core data09 dataPacked09 198 = true :=
  numericU198 Numeric.ok_09_198_a4 Numeric.ok_09_198_a3 Numeric.ok_09_198_a2 Numeric.ok_09_198_b4 Numeric.ok_09_198_b3 Numeric.ok_09_198_b2
private theorem mean09_199 : core data09 dataPacked09 199 = true :=
  numericU199 Numeric.ok_09_199_a4 Numeric.ok_09_199_a3 Numeric.ok_09_199_a2 Numeric.ok_09_199_b4 Numeric.ok_09_199_b3 Numeric.ok_09_199_b2

theorem spanE09V192 : Segment data09 dataPacked09 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean09_192)
  (single mean09_193))
  (join 194 1 1
  (single mean09_194)
  (single mean09_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean09_196)
  (single mean09_197))
  (join 198 1 1
  (single mean09_198)
  (single mean09_199))))

private theorem mean09_200 : core data09 dataPacked09 200 = true :=
  numericU200 Numeric.ok_09_200_a4 Numeric.ok_09_200_a3 Numeric.ok_09_200_b4 Numeric.ok_09_200_b3
private theorem mean09_201 : core data09 dataPacked09 201 = true :=
  numericU201 Numeric.ok_09_201_a4 Numeric.ok_09_201_a3 Numeric.ok_09_201_b4 Numeric.ok_09_201_b3
private theorem mean09_202 : core data09 dataPacked09 202 = true :=
  numericU202 Numeric.ok_09_202_a4 Numeric.ok_09_202_a3 Numeric.ok_09_202_b4 Numeric.ok_09_202_b3
private theorem mean09_203 : core data09 dataPacked09 203 = true :=
  numericU203 Numeric.ok_09_203_a4 Numeric.ok_09_203_a3 Numeric.ok_09_203_b4 Numeric.ok_09_203_b3
private theorem mean09_204 : core data09 dataPacked09 204 = true :=
  numericU204 Numeric.ok_09_204_a4 Numeric.ok_09_204_a3 Numeric.ok_09_204_b4 Numeric.ok_09_204_b3
private theorem mean09_205 : core data09 dataPacked09 205 = true :=
  numericU205 Numeric.ok_09_205_a4 Numeric.ok_09_205_a3 Numeric.ok_09_205_b4 Numeric.ok_09_205_b3
private theorem mean09_206 : core data09 dataPacked09 206 = true :=
  numericU206 Numeric.ok_09_206_a4 Numeric.ok_09_206_a3 Numeric.ok_09_206_b4 Numeric.ok_09_206_b3
private theorem mean09_207 : core data09 dataPacked09 207 = true :=
  numericU207 Numeric.ok_09_207_a4 Numeric.ok_09_207_a3 Numeric.ok_09_207_b4 Numeric.ok_09_207_b3

theorem spanE09V200 : Segment data09 dataPacked09 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean09_200)
  (single mean09_201))
  (join 202 1 1
  (single mean09_202)
  (single mean09_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean09_204)
  (single mean09_205))
  (join 206 1 1
  (single mean09_206)
  (single mean09_207))))

private theorem mean09_208 : core data09 dataPacked09 208 = true :=
  numericU208 Numeric.ok_09_208_a4 Numeric.ok_09_208_a3 Numeric.ok_09_208_b4 Numeric.ok_09_208_b3
private theorem mean09_209 : core data09 dataPacked09 209 = true :=
  numericU209 Numeric.ok_09_209_a4 Numeric.ok_09_209_a3 Numeric.ok_09_209_b4 Numeric.ok_09_209_b3
private theorem mean09_210 : core data09 dataPacked09 210 = true :=
  numericU210 Numeric.ok_09_210_a4 Numeric.ok_09_210_a3 Numeric.ok_09_210_b4 Numeric.ok_09_210_b3
private theorem mean09_211 : core data09 dataPacked09 211 = true :=
  numericU211 Numeric.ok_09_211_a4 Numeric.ok_09_211_a3 Numeric.ok_09_211_b4 Numeric.ok_09_211_b3
private theorem mean09_212 : core data09 dataPacked09 212 = true :=
  numericU212 Numeric.ok_09_212_a4 Numeric.ok_09_212_a3 Numeric.ok_09_212_b4 Numeric.ok_09_212_b3
private theorem mean09_213 : core data09 dataPacked09 213 = true :=
  numericU213 Numeric.ok_09_213_a4 Numeric.ok_09_213_a3 Numeric.ok_09_213_b4 Numeric.ok_09_213_b3
private theorem mean09_214 : core data09 dataPacked09 214 = true :=
  numericU214 Numeric.ok_09_214_a4 Numeric.ok_09_214_a3 Numeric.ok_09_214_b4 Numeric.ok_09_214_b3
private theorem mean09_215 : core data09 dataPacked09 215 = true :=
  numericU215 Numeric.ok_09_215_a4 Numeric.ok_09_215_a3 Numeric.ok_09_215_b4 Numeric.ok_09_215_b3

theorem spanE09V208 : Segment data09 dataPacked09 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean09_208)
  (single mean09_209))
  (join 210 1 1
  (single mean09_210)
  (single mean09_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean09_212)
  (single mean09_213))
  (join 214 1 1
  (single mean09_214)
  (single mean09_215))))

private theorem mean09_216 : core data09 dataPacked09 216 = true :=
  numericU216 Numeric.ok_09_216_a4 Numeric.ok_09_216_a3 Numeric.ok_09_216_b4 Numeric.ok_09_216_b3
private theorem mean09_217 : core data09 dataPacked09 217 = true :=
  numericU217 Numeric.ok_09_217_a4 Numeric.ok_09_217_a3 Numeric.ok_09_217_b4 Numeric.ok_09_217_b3
private theorem mean09_218 : core data09 dataPacked09 218 = true :=
  numericU218 Numeric.ok_09_218_a4 Numeric.ok_09_218_a3 Numeric.ok_09_218_b4 Numeric.ok_09_218_b3
private theorem mean09_219 : core data09 dataPacked09 219 = true :=
  numericU219 Numeric.ok_09_219_a4 Numeric.ok_09_219_a3 Numeric.ok_09_219_b4 Numeric.ok_09_219_b3
private theorem mean09_220 : core data09 dataPacked09 220 = true :=
  numericU220 Numeric.ok_09_220_a4 Numeric.ok_09_220_a3 Numeric.ok_09_220_b4 Numeric.ok_09_220_b3
private theorem mean09_221 : core data09 dataPacked09 221 = true :=
  numericU221 Numeric.ok_09_221_a4 Numeric.ok_09_221_a3 Numeric.ok_09_221_b4 Numeric.ok_09_221_b3
private theorem mean09_222 : core data09 dataPacked09 222 = true :=
  numericU222 Numeric.ok_09_222_a4 Numeric.ok_09_222_a3 Numeric.ok_09_222_b4 Numeric.ok_09_222_b3
private theorem mean09_223 : core data09 dataPacked09 223 = true :=
  numericU223 Numeric.ok_09_223_a4 Numeric.ok_09_223_a3 Numeric.ok_09_223_b4 Numeric.ok_09_223_b3

theorem spanE09V216 : Segment data09 dataPacked09 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean09_216)
  (single mean09_217))
  (join 218 1 1
  (single mean09_218)
  (single mean09_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean09_220)
  (single mean09_221))
  (join 222 1 1
  (single mean09_222)
  (single mean09_223))))

private theorem mean09_224 : core data09 dataPacked09 224 = true :=
  numericU224 Numeric.ok_09_224_a4 Numeric.ok_09_224_a3 Numeric.ok_09_224_b4 Numeric.ok_09_224_b3
private theorem mean09_225 : core data09 dataPacked09 225 = true :=
  numericU225 Numeric.ok_09_225_a4 Numeric.ok_09_225_a3 Numeric.ok_09_225_b4 Numeric.ok_09_225_b3
private theorem mean09_226 : core data09 dataPacked09 226 = true :=
  numericU226 Numeric.ok_09_226_a4 Numeric.ok_09_226_a3 Numeric.ok_09_226_b4 Numeric.ok_09_226_b3
private theorem mean09_227 : core data09 dataPacked09 227 = true :=
  numericU227 Numeric.ok_09_227_a4 Numeric.ok_09_227_a3 Numeric.ok_09_227_b4 Numeric.ok_09_227_b3
private theorem mean09_228 : core data09 dataPacked09 228 = true :=
  numericU228 Numeric.ok_09_228_a4 Numeric.ok_09_228_a3 Numeric.ok_09_228_b4 Numeric.ok_09_228_b3
private theorem mean09_229 : core data09 dataPacked09 229 = true :=
  numericU229 Numeric.ok_09_229_a4 Numeric.ok_09_229_a3 Numeric.ok_09_229_b4 Numeric.ok_09_229_b3
private theorem mean09_230 : core data09 dataPacked09 230 = true :=
  numericU230 Numeric.ok_09_230_a4 Numeric.ok_09_230_a3 Numeric.ok_09_230_b4 Numeric.ok_09_230_b3
private theorem mean09_231 : core data09 dataPacked09 231 = true :=
  numericU231 Numeric.ok_09_231_a4 Numeric.ok_09_231_a3 Numeric.ok_09_231_b4 Numeric.ok_09_231_b3

theorem spanE09V224 : Segment data09 dataPacked09 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean09_224)
  (single mean09_225))
  (join 226 1 1
  (single mean09_226)
  (single mean09_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean09_228)
  (single mean09_229))
  (join 230 1 1
  (single mean09_230)
  (single mean09_231))))

private theorem mean09_232 : core data09 dataPacked09 232 = true :=
  numericU232 Numeric.ok_09_232_a4 Numeric.ok_09_232_a3 Numeric.ok_09_232_b4 Numeric.ok_09_232_b3
private theorem mean09_233 : core data09 dataPacked09 233 = true :=
  numericU233 Numeric.ok_09_233_a4 Numeric.ok_09_233_a3 Numeric.ok_09_233_b4 Numeric.ok_09_233_b3
private theorem mean09_234 : core data09 dataPacked09 234 = true :=
  numericU234 Numeric.ok_09_234_a4 Numeric.ok_09_234_a3 Numeric.ok_09_234_b4 Numeric.ok_09_234_b3
private theorem mean09_235 : core data09 dataPacked09 235 = true :=
  numericU235 Numeric.ok_09_235_a4 Numeric.ok_09_235_a3 Numeric.ok_09_235_b4 Numeric.ok_09_235_b3
private theorem mean09_236 : core data09 dataPacked09 236 = true :=
  numericU236 Numeric.ok_09_236_a4 Numeric.ok_09_236_a3 Numeric.ok_09_236_b4 Numeric.ok_09_236_b3
private theorem mean09_237 : core data09 dataPacked09 237 = true :=
  numericU237 Numeric.ok_09_237_a4 Numeric.ok_09_237_a3 Numeric.ok_09_237_b4 Numeric.ok_09_237_b3
private theorem mean09_238 : core data09 dataPacked09 238 = true :=
  numericU238 Numeric.ok_09_238_a4 Numeric.ok_09_238_a3 Numeric.ok_09_238_b4 Numeric.ok_09_238_b3
private theorem mean09_239 : core data09 dataPacked09 239 = true :=
  numericU239 Numeric.ok_09_239_a4 Numeric.ok_09_239_a3 Numeric.ok_09_239_b4 Numeric.ok_09_239_b3

theorem spanE09V232 : Segment data09 dataPacked09 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean09_232)
  (single mean09_233))
  (join 234 1 1
  (single mean09_234)
  (single mean09_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean09_236)
  (single mean09_237))
  (join 238 1 1
  (single mean09_238)
  (single mean09_239))))

private theorem mean09_240 : core data09 dataPacked09 240 = true :=
  numericU240 Numeric.ok_09_240_a4 Numeric.ok_09_240_a3 Numeric.ok_09_240_b4 Numeric.ok_09_240_b3
private theorem mean09_241 : core data09 dataPacked09 241 = true :=
  numericU241 Numeric.ok_09_241_a4 Numeric.ok_09_241_a3 Numeric.ok_09_241_b4 Numeric.ok_09_241_b3
private theorem mean09_242 : core data09 dataPacked09 242 = true :=
  numericU242 Numeric.ok_09_242_a4 Numeric.ok_09_242_a3 Numeric.ok_09_242_b4 Numeric.ok_09_242_b3
private theorem mean09_243 : core data09 dataPacked09 243 = true :=
  numericU243 Numeric.ok_09_243_a4 Numeric.ok_09_243_a3 Numeric.ok_09_243_b4 Numeric.ok_09_243_b3
private theorem mean09_244 : core data09 dataPacked09 244 = true :=
  numericU244 Numeric.ok_09_244_a4 Numeric.ok_09_244_a3 Numeric.ok_09_244_b4 Numeric.ok_09_244_b3
private theorem mean09_245 : core data09 dataPacked09 245 = true :=
  numericU245 Numeric.ok_09_245_a4 Numeric.ok_09_245_a3 Numeric.ok_09_245_b4 Numeric.ok_09_245_b3
private theorem mean09_246 : core data09 dataPacked09 246 = true :=
  numericU246 Numeric.ok_09_246_a4 Numeric.ok_09_246_a3 Numeric.ok_09_246_b4 Numeric.ok_09_246_b3
private theorem mean09_247 : core data09 dataPacked09 247 = true :=
  numericU247 Numeric.ok_09_247_a4 Numeric.ok_09_247_a3 Numeric.ok_09_247_b4 Numeric.ok_09_247_b3

theorem spanE09V240 : Segment data09 dataPacked09 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean09_240)
  (single mean09_241))
  (join 242 1 1
  (single mean09_242)
  (single mean09_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean09_244)
  (single mean09_245))
  (join 246 1 1
  (single mean09_246)
  (single mean09_247))))

private theorem mean09_248 : core data09 dataPacked09 248 = true :=
  numericU248 Numeric.ok_09_248_a4 Numeric.ok_09_248_a3 Numeric.ok_09_248_b4 Numeric.ok_09_248_b3
private theorem mean09_249 : core data09 dataPacked09 249 = true :=
  numericU249 Numeric.ok_09_249_a4 Numeric.ok_09_249_a3 Numeric.ok_09_249_b4 Numeric.ok_09_249_b3
private theorem mean09_250 : core data09 dataPacked09 250 = true :=
  numericU250 Numeric.ok_09_250_a4 Numeric.ok_09_250_a3 Numeric.ok_09_250_b4 Numeric.ok_09_250_b3
private theorem mean09_251 : core data09 dataPacked09 251 = true :=
  numericU251 Numeric.ok_09_251_a4 Numeric.ok_09_251_a3 Numeric.ok_09_251_b4 Numeric.ok_09_251_b3
private theorem mean09_252 : core data09 dataPacked09 252 = true :=
  numericU252 Numeric.ok_09_252_a4 Numeric.ok_09_252_a3 Numeric.ok_09_252_b4 Numeric.ok_09_252_b3
private theorem mean09_253 : core data09 dataPacked09 253 = true :=
  numericU253 Numeric.ok_09_253_a4 Numeric.ok_09_253_a3 Numeric.ok_09_253_b4 Numeric.ok_09_253_b3
private theorem mean09_254 : core data09 dataPacked09 254 = true :=
  numericU254 Numeric.ok_09_254_a4 Numeric.ok_09_254_a3 Numeric.ok_09_254_b4 Numeric.ok_09_254_b3
private theorem mean09_255 : core data09 dataPacked09 255 = true :=
  numericU255 Numeric.ok_09_255_a4 Numeric.ok_09_255_a3 Numeric.ok_09_255_b4 Numeric.ok_09_255_b3

theorem spanE09V248 : Segment data09 dataPacked09 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean09_248)
  (single mean09_249))
  (join 250 1 1
  (single mean09_250)
  (single mean09_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean09_252)
  (single mean09_253))
  (join 254 1 1
  (single mean09_254)
  (single mean09_255))))

private theorem mean09_256 : core data09 dataPacked09 256 = true :=
  numericU256 Numeric.ok_09_256_a4 Numeric.ok_09_256_a3 Numeric.ok_09_256_b4 Numeric.ok_09_256_b3
private theorem mean09_257 : core data09 dataPacked09 257 = true :=
  numericU257 Numeric.ok_09_257_a4 Numeric.ok_09_257_a3 Numeric.ok_09_257_b4 Numeric.ok_09_257_b3
private theorem mean09_258 : core data09 dataPacked09 258 = true :=
  numericU258 Numeric.ok_09_258_a4 Numeric.ok_09_258_a3 Numeric.ok_09_258_b4 Numeric.ok_09_258_b3
private theorem mean09_259 : core data09 dataPacked09 259 = true :=
  numericU259 Numeric.ok_09_259_a4 Numeric.ok_09_259_a3 Numeric.ok_09_259_b4 Numeric.ok_09_259_b3
private theorem mean09_260 : core data09 dataPacked09 260 = true :=
  numericU260 Numeric.ok_09_260_a4 Numeric.ok_09_260_a3 Numeric.ok_09_260_b4 Numeric.ok_09_260_b3
private theorem mean09_261 : core data09 dataPacked09 261 = true :=
  numericU261 Numeric.ok_09_261_a4 Numeric.ok_09_261_a3 Numeric.ok_09_261_b4 Numeric.ok_09_261_b3
private theorem mean09_262 : core data09 dataPacked09 262 = true :=
  numericU262 Numeric.ok_09_262_a4 Numeric.ok_09_262_a3 Numeric.ok_09_262_b4 Numeric.ok_09_262_b3
private theorem mean09_263 : core data09 dataPacked09 263 = true :=
  numericU263 Numeric.ok_09_263_a4 Numeric.ok_09_263_a3 Numeric.ok_09_263_b4 Numeric.ok_09_263_b3

theorem spanE09V256 : Segment data09 dataPacked09 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean09_256)
  (single mean09_257))
  (join 258 1 1
  (single mean09_258)
  (single mean09_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean09_260)
  (single mean09_261))
  (join 262 1 1
  (single mean09_262)
  (single mean09_263))))

private theorem mean09_264 : core data09 dataPacked09 264 = true :=
  numericU264 Numeric.ok_09_264_a4 Numeric.ok_09_264_a3 Numeric.ok_09_264_b4 Numeric.ok_09_264_b3
private theorem mean09_265 : core data09 dataPacked09 265 = true :=
  numericU265 Numeric.ok_09_265_a4 Numeric.ok_09_265_a3 Numeric.ok_09_265_b4 Numeric.ok_09_265_b3
private theorem mean09_266 : core data09 dataPacked09 266 = true :=
  numericU266 Numeric.ok_09_266_a4 Numeric.ok_09_266_a3 Numeric.ok_09_266_b4 Numeric.ok_09_266_b3
private theorem mean09_267 : core data09 dataPacked09 267 = true :=
  numericU267 Numeric.ok_09_267_a4 Numeric.ok_09_267_a3 Numeric.ok_09_267_b4 Numeric.ok_09_267_b3
private theorem mean09_268 : core data09 dataPacked09 268 = true :=
  numericU268 Numeric.ok_09_268_a4 Numeric.ok_09_268_a3 Numeric.ok_09_268_b4 Numeric.ok_09_268_b3
private theorem mean09_269 : core data09 dataPacked09 269 = true :=
  numericU269 Numeric.ok_09_269_a4 Numeric.ok_09_269_a3 Numeric.ok_09_269_b4 Numeric.ok_09_269_b3
private theorem mean09_270 : core data09 dataPacked09 270 = true :=
  numericU270 Numeric.ok_09_270_a4 Numeric.ok_09_270_a3 Numeric.ok_09_270_b4 Numeric.ok_09_270_b3
private theorem mean09_271 : core data09 dataPacked09 271 = true :=
  numericU271 Numeric.ok_09_271_a4 Numeric.ok_09_271_a3 Numeric.ok_09_271_b4 Numeric.ok_09_271_b3

theorem spanE09V264 : Segment data09 dataPacked09 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean09_264)
  (single mean09_265))
  (join 266 1 1
  (single mean09_266)
  (single mean09_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean09_268)
  (single mean09_269))
  (join 270 1 1
  (single mean09_270)
  (single mean09_271))))

private theorem mean09_272 : core data09 dataPacked09 272 = true :=
  numericU272 Numeric.ok_09_272_a4 Numeric.ok_09_272_a3 Numeric.ok_09_272_b4 Numeric.ok_09_272_b3
private theorem mean09_273 : core data09 dataPacked09 273 = true :=
  numericU273 Numeric.ok_09_273_a4 Numeric.ok_09_273_a3 Numeric.ok_09_273_b4 Numeric.ok_09_273_b3
private theorem mean09_274 : core data09 dataPacked09 274 = true :=
  numericU274 Numeric.ok_09_274_a4 Numeric.ok_09_274_a3 Numeric.ok_09_274_b4 Numeric.ok_09_274_b3
private theorem mean09_275 : core data09 dataPacked09 275 = true :=
  numericU275 Numeric.ok_09_275_a4 Numeric.ok_09_275_a3 Numeric.ok_09_275_b4 Numeric.ok_09_275_b3
private theorem mean09_276 : core data09 dataPacked09 276 = true :=
  numericU276 Numeric.ok_09_276_a4 Numeric.ok_09_276_a3 Numeric.ok_09_276_b4 Numeric.ok_09_276_b3
private theorem mean09_277 : core data09 dataPacked09 277 = true :=
  numericU277 Numeric.ok_09_277_a4 Numeric.ok_09_277_a3 Numeric.ok_09_277_b4 Numeric.ok_09_277_b3
private theorem mean09_278 : core data09 dataPacked09 278 = true :=
  numericU278 Numeric.ok_09_278_a4 Numeric.ok_09_278_a3 Numeric.ok_09_278_b4 Numeric.ok_09_278_b3
private theorem mean09_279 : core data09 dataPacked09 279 = true :=
  numericU279 Numeric.ok_09_279_a4 Numeric.ok_09_279_a3 Numeric.ok_09_279_b4 Numeric.ok_09_279_b3

theorem spanE09V272 : Segment data09 dataPacked09 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean09_272)
  (single mean09_273))
  (join 274 1 1
  (single mean09_274)
  (single mean09_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean09_276)
  (single mean09_277))
  (join 278 1 1
  (single mean09_278)
  (single mean09_279))))

private theorem mean09_280 : core data09 dataPacked09 280 = true :=
  numericU280 Numeric.ok_09_280_a4 Numeric.ok_09_280_a3 Numeric.ok_09_280_b4 Numeric.ok_09_280_b3
private theorem mean09_281 : core data09 dataPacked09 281 = true :=
  numericU281 Numeric.ok_09_281_a4 Numeric.ok_09_281_a3 Numeric.ok_09_281_b4 Numeric.ok_09_281_b3
private theorem mean09_282 : core data09 dataPacked09 282 = true :=
  numericU282 Numeric.ok_09_282_a4 Numeric.ok_09_282_a3 Numeric.ok_09_282_b4 Numeric.ok_09_282_b3
private theorem mean09_283 : core data09 dataPacked09 283 = true :=
  numericU283 Numeric.ok_09_283_a4 Numeric.ok_09_283_a3 Numeric.ok_09_283_b4 Numeric.ok_09_283_b3
private theorem mean09_284 : core data09 dataPacked09 284 = true :=
  numericU284 Numeric.ok_09_284_a4 Numeric.ok_09_284_a3 Numeric.ok_09_284_b4 Numeric.ok_09_284_b3
private theorem mean09_285 : core data09 dataPacked09 285 = true :=
  numericU285 Numeric.ok_09_285_a4 Numeric.ok_09_285_a3 Numeric.ok_09_285_b4 Numeric.ok_09_285_b3
private theorem mean09_286 : core data09 dataPacked09 286 = true :=
  numericU286 Numeric.ok_09_286_a4 Numeric.ok_09_286_a3 Numeric.ok_09_286_b4 Numeric.ok_09_286_b3
private theorem mean09_287 : core data09 dataPacked09 287 = true :=
  numericU287 Numeric.ok_09_287_a4 Numeric.ok_09_287_a3 Numeric.ok_09_287_b4 Numeric.ok_09_287_b3

theorem spanE09V280 : Segment data09 dataPacked09 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean09_280)
  (single mean09_281))
  (join 282 1 1
  (single mean09_282)
  (single mean09_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean09_284)
  (single mean09_285))
  (join 286 1 1
  (single mean09_286)
  (single mean09_287))))

private theorem mean09_288 : core data09 dataPacked09 288 = true :=
  numericU288 Numeric.ok_09_288_a4 Numeric.ok_09_288_a3 Numeric.ok_09_288_b4 Numeric.ok_09_288_b3
private theorem mean09_289 : core data09 dataPacked09 289 = true :=
  numericU289 Numeric.ok_09_289_a4 Numeric.ok_09_289_a3 Numeric.ok_09_289_b4 Numeric.ok_09_289_b3
private theorem mean09_290 : core data09 dataPacked09 290 = true :=
  numericU290 Numeric.ok_09_290_a4 Numeric.ok_09_290_a3 Numeric.ok_09_290_b4 Numeric.ok_09_290_b3
private theorem mean09_291 : core data09 dataPacked09 291 = true :=
  numericU291 Numeric.ok_09_291_a4 Numeric.ok_09_291_a3 Numeric.ok_09_291_b4 Numeric.ok_09_291_b3
private theorem mean09_292 : core data09 dataPacked09 292 = true :=
  numericU292 Numeric.ok_09_292_a4 Numeric.ok_09_292_a3 Numeric.ok_09_292_b4 Numeric.ok_09_292_b3
private theorem mean09_293 : core data09 dataPacked09 293 = true :=
  numericU293 Numeric.ok_09_293_a4 Numeric.ok_09_293_a3 Numeric.ok_09_293_b4 Numeric.ok_09_293_b3
private theorem mean09_294 : core data09 dataPacked09 294 = true :=
  numericU294 Numeric.ok_09_294_a4 Numeric.ok_09_294_a3 Numeric.ok_09_294_b4 Numeric.ok_09_294_b3
private theorem mean09_295 : core data09 dataPacked09 295 = true :=
  numericU295 Numeric.ok_09_295_a4 Numeric.ok_09_295_a3 Numeric.ok_09_295_b4 Numeric.ok_09_295_b3

theorem spanE09V288 : Segment data09 dataPacked09 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean09_288)
  (single mean09_289))
  (join 290 1 1
  (single mean09_290)
  (single mean09_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean09_292)
  (single mean09_293))
  (join 294 1 1
  (single mean09_294)
  (single mean09_295))))

private theorem mean09_296 : core data09 dataPacked09 296 = true :=
  numericU296 Numeric.ok_09_296_a4 Numeric.ok_09_296_a3 Numeric.ok_09_296_b4 Numeric.ok_09_296_b3
private theorem mean09_297 : core data09 dataPacked09 297 = true :=
  numericU297 Numeric.ok_09_297_a4 Numeric.ok_09_297_a3 Numeric.ok_09_297_b4 Numeric.ok_09_297_b3
private theorem mean09_298 : core data09 dataPacked09 298 = true :=
  numericU298 Numeric.ok_09_298_a4 Numeric.ok_09_298_a3 Numeric.ok_09_298_b4 Numeric.ok_09_298_b3
private theorem mean09_299 : core data09 dataPacked09 299 = true :=
  numericU299 Numeric.ok_09_299_a4 Numeric.ok_09_299_a3 Numeric.ok_09_299_b4 Numeric.ok_09_299_b3
private theorem mean09_300 : core data09 dataPacked09 300 = true :=
  numericU300 Numeric.ok_09_300_a4 Numeric.ok_09_300_b4

theorem spanE09V296 : Segment data09 dataPacked09 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean09_296)
  (single mean09_297))
  (join 298 1 2
  (single mean09_298)
  (join 299 1 1
  (single mean09_299)
  (single mean09_300))))


end Reservations.Exterior.CertKernel.Ultra
