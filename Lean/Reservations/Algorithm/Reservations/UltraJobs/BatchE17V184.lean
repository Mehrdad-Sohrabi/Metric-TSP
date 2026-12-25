import Reservations.UltraData17
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E17V184
import Reservations.Numeric.E17V192
import Reservations.Numeric.E17V200
import Reservations.Numeric.E17V208
import Reservations.Numeric.E17V216
import Reservations.Numeric.E17V224
import Reservations.Numeric.E17V232
import Reservations.Numeric.E17V240
import Reservations.Numeric.E17V248
import Reservations.Numeric.E17V256
import Reservations.Numeric.E17V264
import Reservations.Numeric.E17V272
import Reservations.Numeric.E17V280
import Reservations.Numeric.E17V288
import Reservations.Numeric.E17V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean17_184 : core data17 dataPacked17 184 = true :=
  numericU184 Numeric.ok_17_184_a4 Numeric.ok_17_184_a3 Numeric.ok_17_184_a2 Numeric.ok_17_184_b4 Numeric.ok_17_184_b3 Numeric.ok_17_184_b2
private theorem mean17_185 : core data17 dataPacked17 185 = true :=
  numericU185 Numeric.ok_17_185_a4 Numeric.ok_17_185_a3 Numeric.ok_17_185_a2 Numeric.ok_17_185_b4 Numeric.ok_17_185_b3 Numeric.ok_17_185_b2
private theorem mean17_186 : core data17 dataPacked17 186 = true :=
  numericU186 Numeric.ok_17_186_a4 Numeric.ok_17_186_a3 Numeric.ok_17_186_a2 Numeric.ok_17_186_b4 Numeric.ok_17_186_b3 Numeric.ok_17_186_b2
private theorem mean17_187 : core data17 dataPacked17 187 = true :=
  numericU187 Numeric.ok_17_187_a4 Numeric.ok_17_187_a3 Numeric.ok_17_187_a2 Numeric.ok_17_187_b4 Numeric.ok_17_187_b3 Numeric.ok_17_187_b2
private theorem mean17_188 : core data17 dataPacked17 188 = true :=
  numericU188 Numeric.ok_17_188_a4 Numeric.ok_17_188_a3 Numeric.ok_17_188_a2 Numeric.ok_17_188_b4 Numeric.ok_17_188_b3 Numeric.ok_17_188_b2
private theorem mean17_189 : core data17 dataPacked17 189 = true :=
  numericU189 Numeric.ok_17_189_a4 Numeric.ok_17_189_a3 Numeric.ok_17_189_a2 Numeric.ok_17_189_b4 Numeric.ok_17_189_b3 Numeric.ok_17_189_b2
private theorem mean17_190 : core data17 dataPacked17 190 = true :=
  numericU190 Numeric.ok_17_190_a4 Numeric.ok_17_190_a3 Numeric.ok_17_190_a2 Numeric.ok_17_190_b4 Numeric.ok_17_190_b3 Numeric.ok_17_190_b2
private theorem mean17_191 : core data17 dataPacked17 191 = true :=
  numericU191 Numeric.ok_17_191_a4 Numeric.ok_17_191_a3 Numeric.ok_17_191_a2 Numeric.ok_17_191_b4 Numeric.ok_17_191_b3 Numeric.ok_17_191_b2

theorem spanE17V184 : Segment data17 dataPacked17 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean17_184)
  (single mean17_185))
  (join 186 1 1
  (single mean17_186)
  (single mean17_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean17_188)
  (single mean17_189))
  (join 190 1 1
  (single mean17_190)
  (single mean17_191))))

private theorem mean17_192 : core data17 dataPacked17 192 = true :=
  numericU192 Numeric.ok_17_192_a4 Numeric.ok_17_192_a3 Numeric.ok_17_192_a2 Numeric.ok_17_192_b4 Numeric.ok_17_192_b3 Numeric.ok_17_192_b2
private theorem mean17_193 : core data17 dataPacked17 193 = true :=
  numericU193 Numeric.ok_17_193_a4 Numeric.ok_17_193_a3 Numeric.ok_17_193_a2 Numeric.ok_17_193_b4 Numeric.ok_17_193_b3 Numeric.ok_17_193_b2
private theorem mean17_194 : core data17 dataPacked17 194 = true :=
  numericU194 Numeric.ok_17_194_a4 Numeric.ok_17_194_a3 Numeric.ok_17_194_a2 Numeric.ok_17_194_b4 Numeric.ok_17_194_b3 Numeric.ok_17_194_b2
private theorem mean17_195 : core data17 dataPacked17 195 = true :=
  numericU195 Numeric.ok_17_195_a4 Numeric.ok_17_195_a3 Numeric.ok_17_195_a2 Numeric.ok_17_195_b4 Numeric.ok_17_195_b3 Numeric.ok_17_195_b2
private theorem mean17_196 : core data17 dataPacked17 196 = true :=
  numericU196 Numeric.ok_17_196_a4 Numeric.ok_17_196_a3 Numeric.ok_17_196_a2 Numeric.ok_17_196_b4 Numeric.ok_17_196_b3 Numeric.ok_17_196_b2
private theorem mean17_197 : core data17 dataPacked17 197 = true :=
  numericU197 Numeric.ok_17_197_a4 Numeric.ok_17_197_a3 Numeric.ok_17_197_a2 Numeric.ok_17_197_b4 Numeric.ok_17_197_b3 Numeric.ok_17_197_b2
private theorem mean17_198 : core data17 dataPacked17 198 = true :=
  numericU198 Numeric.ok_17_198_a4 Numeric.ok_17_198_a3 Numeric.ok_17_198_a2 Numeric.ok_17_198_b4 Numeric.ok_17_198_b3 Numeric.ok_17_198_b2
private theorem mean17_199 : core data17 dataPacked17 199 = true :=
  numericU199 Numeric.ok_17_199_a4 Numeric.ok_17_199_a3 Numeric.ok_17_199_a2 Numeric.ok_17_199_b4 Numeric.ok_17_199_b3 Numeric.ok_17_199_b2

theorem spanE17V192 : Segment data17 dataPacked17 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean17_192)
  (single mean17_193))
  (join 194 1 1
  (single mean17_194)
  (single mean17_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean17_196)
  (single mean17_197))
  (join 198 1 1
  (single mean17_198)
  (single mean17_199))))

private theorem mean17_200 : core data17 dataPacked17 200 = true :=
  numericU200 Numeric.ok_17_200_a4 Numeric.ok_17_200_a3 Numeric.ok_17_200_b4 Numeric.ok_17_200_b3
private theorem mean17_201 : core data17 dataPacked17 201 = true :=
  numericU201 Numeric.ok_17_201_a4 Numeric.ok_17_201_a3 Numeric.ok_17_201_b4 Numeric.ok_17_201_b3
private theorem mean17_202 : core data17 dataPacked17 202 = true :=
  numericU202 Numeric.ok_17_202_a4 Numeric.ok_17_202_a3 Numeric.ok_17_202_b4 Numeric.ok_17_202_b3
private theorem mean17_203 : core data17 dataPacked17 203 = true :=
  numericU203 Numeric.ok_17_203_a4 Numeric.ok_17_203_a3 Numeric.ok_17_203_b4 Numeric.ok_17_203_b3
private theorem mean17_204 : core data17 dataPacked17 204 = true :=
  numericU204 Numeric.ok_17_204_a4 Numeric.ok_17_204_a3 Numeric.ok_17_204_b4 Numeric.ok_17_204_b3
private theorem mean17_205 : core data17 dataPacked17 205 = true :=
  numericU205 Numeric.ok_17_205_a4 Numeric.ok_17_205_a3 Numeric.ok_17_205_b4 Numeric.ok_17_205_b3
private theorem mean17_206 : core data17 dataPacked17 206 = true :=
  numericU206 Numeric.ok_17_206_a4 Numeric.ok_17_206_a3 Numeric.ok_17_206_b4 Numeric.ok_17_206_b3
private theorem mean17_207 : core data17 dataPacked17 207 = true :=
  numericU207 Numeric.ok_17_207_a4 Numeric.ok_17_207_a3 Numeric.ok_17_207_b4 Numeric.ok_17_207_b3

theorem spanE17V200 : Segment data17 dataPacked17 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean17_200)
  (single mean17_201))
  (join 202 1 1
  (single mean17_202)
  (single mean17_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean17_204)
  (single mean17_205))
  (join 206 1 1
  (single mean17_206)
  (single mean17_207))))

private theorem mean17_208 : core data17 dataPacked17 208 = true :=
  numericU208 Numeric.ok_17_208_a4 Numeric.ok_17_208_a3 Numeric.ok_17_208_b4 Numeric.ok_17_208_b3
private theorem mean17_209 : core data17 dataPacked17 209 = true :=
  numericU209 Numeric.ok_17_209_a4 Numeric.ok_17_209_a3 Numeric.ok_17_209_b4 Numeric.ok_17_209_b3
private theorem mean17_210 : core data17 dataPacked17 210 = true :=
  numericU210 Numeric.ok_17_210_a4 Numeric.ok_17_210_a3 Numeric.ok_17_210_b4 Numeric.ok_17_210_b3
private theorem mean17_211 : core data17 dataPacked17 211 = true :=
  numericU211 Numeric.ok_17_211_a4 Numeric.ok_17_211_a3 Numeric.ok_17_211_b4 Numeric.ok_17_211_b3
private theorem mean17_212 : core data17 dataPacked17 212 = true :=
  numericU212 Numeric.ok_17_212_a4 Numeric.ok_17_212_a3 Numeric.ok_17_212_b4 Numeric.ok_17_212_b3
private theorem mean17_213 : core data17 dataPacked17 213 = true :=
  numericU213 Numeric.ok_17_213_a4 Numeric.ok_17_213_a3 Numeric.ok_17_213_b4 Numeric.ok_17_213_b3
private theorem mean17_214 : core data17 dataPacked17 214 = true :=
  numericU214 Numeric.ok_17_214_a4 Numeric.ok_17_214_a3 Numeric.ok_17_214_b4 Numeric.ok_17_214_b3
private theorem mean17_215 : core data17 dataPacked17 215 = true :=
  numericU215 Numeric.ok_17_215_a4 Numeric.ok_17_215_a3 Numeric.ok_17_215_b4 Numeric.ok_17_215_b3

theorem spanE17V208 : Segment data17 dataPacked17 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean17_208)
  (single mean17_209))
  (join 210 1 1
  (single mean17_210)
  (single mean17_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean17_212)
  (single mean17_213))
  (join 214 1 1
  (single mean17_214)
  (single mean17_215))))

private theorem mean17_216 : core data17 dataPacked17 216 = true :=
  numericU216 Numeric.ok_17_216_a4 Numeric.ok_17_216_a3 Numeric.ok_17_216_b4 Numeric.ok_17_216_b3
private theorem mean17_217 : core data17 dataPacked17 217 = true :=
  numericU217 Numeric.ok_17_217_a4 Numeric.ok_17_217_a3 Numeric.ok_17_217_b4 Numeric.ok_17_217_b3
private theorem mean17_218 : core data17 dataPacked17 218 = true :=
  numericU218 Numeric.ok_17_218_a4 Numeric.ok_17_218_a3 Numeric.ok_17_218_b4 Numeric.ok_17_218_b3
private theorem mean17_219 : core data17 dataPacked17 219 = true :=
  numericU219 Numeric.ok_17_219_a4 Numeric.ok_17_219_a3 Numeric.ok_17_219_b4 Numeric.ok_17_219_b3
private theorem mean17_220 : core data17 dataPacked17 220 = true :=
  numericU220 Numeric.ok_17_220_a4 Numeric.ok_17_220_a3 Numeric.ok_17_220_b4 Numeric.ok_17_220_b3
private theorem mean17_221 : core data17 dataPacked17 221 = true :=
  numericU221 Numeric.ok_17_221_a4 Numeric.ok_17_221_a3 Numeric.ok_17_221_b4 Numeric.ok_17_221_b3
private theorem mean17_222 : core data17 dataPacked17 222 = true :=
  numericU222 Numeric.ok_17_222_a4 Numeric.ok_17_222_a3 Numeric.ok_17_222_b4 Numeric.ok_17_222_b3
private theorem mean17_223 : core data17 dataPacked17 223 = true :=
  numericU223 Numeric.ok_17_223_a4 Numeric.ok_17_223_a3 Numeric.ok_17_223_b4 Numeric.ok_17_223_b3

theorem spanE17V216 : Segment data17 dataPacked17 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean17_216)
  (single mean17_217))
  (join 218 1 1
  (single mean17_218)
  (single mean17_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean17_220)
  (single mean17_221))
  (join 222 1 1
  (single mean17_222)
  (single mean17_223))))

private theorem mean17_224 : core data17 dataPacked17 224 = true :=
  numericU224 Numeric.ok_17_224_a4 Numeric.ok_17_224_a3 Numeric.ok_17_224_b4 Numeric.ok_17_224_b3
private theorem mean17_225 : core data17 dataPacked17 225 = true :=
  numericU225 Numeric.ok_17_225_a4 Numeric.ok_17_225_a3 Numeric.ok_17_225_b4 Numeric.ok_17_225_b3
private theorem mean17_226 : core data17 dataPacked17 226 = true :=
  numericU226 Numeric.ok_17_226_a4 Numeric.ok_17_226_a3 Numeric.ok_17_226_b4 Numeric.ok_17_226_b3
private theorem mean17_227 : core data17 dataPacked17 227 = true :=
  numericU227 Numeric.ok_17_227_a4 Numeric.ok_17_227_a3 Numeric.ok_17_227_b4 Numeric.ok_17_227_b3
private theorem mean17_228 : core data17 dataPacked17 228 = true :=
  numericU228 Numeric.ok_17_228_a4 Numeric.ok_17_228_a3 Numeric.ok_17_228_b4 Numeric.ok_17_228_b3
private theorem mean17_229 : core data17 dataPacked17 229 = true :=
  numericU229 Numeric.ok_17_229_a4 Numeric.ok_17_229_a3 Numeric.ok_17_229_b4 Numeric.ok_17_229_b3
private theorem mean17_230 : core data17 dataPacked17 230 = true :=
  numericU230 Numeric.ok_17_230_a4 Numeric.ok_17_230_a3 Numeric.ok_17_230_b4 Numeric.ok_17_230_b3
private theorem mean17_231 : core data17 dataPacked17 231 = true :=
  numericU231 Numeric.ok_17_231_a4 Numeric.ok_17_231_a3 Numeric.ok_17_231_b4 Numeric.ok_17_231_b3

theorem spanE17V224 : Segment data17 dataPacked17 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean17_224)
  (single mean17_225))
  (join 226 1 1
  (single mean17_226)
  (single mean17_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean17_228)
  (single mean17_229))
  (join 230 1 1
  (single mean17_230)
  (single mean17_231))))

private theorem mean17_232 : core data17 dataPacked17 232 = true :=
  numericU232 Numeric.ok_17_232_a4 Numeric.ok_17_232_a3 Numeric.ok_17_232_b4 Numeric.ok_17_232_b3
private theorem mean17_233 : core data17 dataPacked17 233 = true :=
  numericU233 Numeric.ok_17_233_a4 Numeric.ok_17_233_a3 Numeric.ok_17_233_b4 Numeric.ok_17_233_b3
private theorem mean17_234 : core data17 dataPacked17 234 = true :=
  numericU234 Numeric.ok_17_234_a4 Numeric.ok_17_234_a3 Numeric.ok_17_234_b4 Numeric.ok_17_234_b3
private theorem mean17_235 : core data17 dataPacked17 235 = true :=
  numericU235 Numeric.ok_17_235_a4 Numeric.ok_17_235_a3 Numeric.ok_17_235_b4 Numeric.ok_17_235_b3
private theorem mean17_236 : core data17 dataPacked17 236 = true :=
  numericU236 Numeric.ok_17_236_a4 Numeric.ok_17_236_a3 Numeric.ok_17_236_b4 Numeric.ok_17_236_b3
private theorem mean17_237 : core data17 dataPacked17 237 = true :=
  numericU237 Numeric.ok_17_237_a4 Numeric.ok_17_237_a3 Numeric.ok_17_237_b4 Numeric.ok_17_237_b3
private theorem mean17_238 : core data17 dataPacked17 238 = true :=
  numericU238 Numeric.ok_17_238_a4 Numeric.ok_17_238_a3 Numeric.ok_17_238_b4 Numeric.ok_17_238_b3
private theorem mean17_239 : core data17 dataPacked17 239 = true :=
  numericU239 Numeric.ok_17_239_a4 Numeric.ok_17_239_a3 Numeric.ok_17_239_b4 Numeric.ok_17_239_b3

theorem spanE17V232 : Segment data17 dataPacked17 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean17_232)
  (single mean17_233))
  (join 234 1 1
  (single mean17_234)
  (single mean17_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean17_236)
  (single mean17_237))
  (join 238 1 1
  (single mean17_238)
  (single mean17_239))))

private theorem mean17_240 : core data17 dataPacked17 240 = true :=
  numericU240 Numeric.ok_17_240_a4 Numeric.ok_17_240_a3 Numeric.ok_17_240_b4 Numeric.ok_17_240_b3
private theorem mean17_241 : core data17 dataPacked17 241 = true :=
  numericU241 Numeric.ok_17_241_a4 Numeric.ok_17_241_a3 Numeric.ok_17_241_b4 Numeric.ok_17_241_b3
private theorem mean17_242 : core data17 dataPacked17 242 = true :=
  numericU242 Numeric.ok_17_242_a4 Numeric.ok_17_242_a3 Numeric.ok_17_242_b4 Numeric.ok_17_242_b3
private theorem mean17_243 : core data17 dataPacked17 243 = true :=
  numericU243 Numeric.ok_17_243_a4 Numeric.ok_17_243_a3 Numeric.ok_17_243_b4 Numeric.ok_17_243_b3
private theorem mean17_244 : core data17 dataPacked17 244 = true :=
  numericU244 Numeric.ok_17_244_a4 Numeric.ok_17_244_a3 Numeric.ok_17_244_b4 Numeric.ok_17_244_b3
private theorem mean17_245 : core data17 dataPacked17 245 = true :=
  numericU245 Numeric.ok_17_245_a4 Numeric.ok_17_245_a3 Numeric.ok_17_245_b4 Numeric.ok_17_245_b3
private theorem mean17_246 : core data17 dataPacked17 246 = true :=
  numericU246 Numeric.ok_17_246_a4 Numeric.ok_17_246_a3 Numeric.ok_17_246_b4 Numeric.ok_17_246_b3
private theorem mean17_247 : core data17 dataPacked17 247 = true :=
  numericU247 Numeric.ok_17_247_a4 Numeric.ok_17_247_a3 Numeric.ok_17_247_b4 Numeric.ok_17_247_b3

theorem spanE17V240 : Segment data17 dataPacked17 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean17_240)
  (single mean17_241))
  (join 242 1 1
  (single mean17_242)
  (single mean17_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean17_244)
  (single mean17_245))
  (join 246 1 1
  (single mean17_246)
  (single mean17_247))))

private theorem mean17_248 : core data17 dataPacked17 248 = true :=
  numericU248 Numeric.ok_17_248_a4 Numeric.ok_17_248_a3 Numeric.ok_17_248_b4 Numeric.ok_17_248_b3
private theorem mean17_249 : core data17 dataPacked17 249 = true :=
  numericU249 Numeric.ok_17_249_a4 Numeric.ok_17_249_a3 Numeric.ok_17_249_b4 Numeric.ok_17_249_b3
private theorem mean17_250 : core data17 dataPacked17 250 = true :=
  numericU250 Numeric.ok_17_250_a4 Numeric.ok_17_250_a3 Numeric.ok_17_250_b4 Numeric.ok_17_250_b3
private theorem mean17_251 : core data17 dataPacked17 251 = true :=
  numericU251 Numeric.ok_17_251_a4 Numeric.ok_17_251_a3 Numeric.ok_17_251_b4 Numeric.ok_17_251_b3
private theorem mean17_252 : core data17 dataPacked17 252 = true :=
  numericU252 Numeric.ok_17_252_a4 Numeric.ok_17_252_a3 Numeric.ok_17_252_b4 Numeric.ok_17_252_b3
private theorem mean17_253 : core data17 dataPacked17 253 = true :=
  numericU253 Numeric.ok_17_253_a4 Numeric.ok_17_253_a3 Numeric.ok_17_253_b4 Numeric.ok_17_253_b3
private theorem mean17_254 : core data17 dataPacked17 254 = true :=
  numericU254 Numeric.ok_17_254_a4 Numeric.ok_17_254_a3 Numeric.ok_17_254_b4 Numeric.ok_17_254_b3
private theorem mean17_255 : core data17 dataPacked17 255 = true :=
  numericU255 Numeric.ok_17_255_a4 Numeric.ok_17_255_a3 Numeric.ok_17_255_b4 Numeric.ok_17_255_b3

theorem spanE17V248 : Segment data17 dataPacked17 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean17_248)
  (single mean17_249))
  (join 250 1 1
  (single mean17_250)
  (single mean17_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean17_252)
  (single mean17_253))
  (join 254 1 1
  (single mean17_254)
  (single mean17_255))))

private theorem mean17_256 : core data17 dataPacked17 256 = true :=
  numericU256 Numeric.ok_17_256_a4 Numeric.ok_17_256_a3 Numeric.ok_17_256_b4 Numeric.ok_17_256_b3
private theorem mean17_257 : core data17 dataPacked17 257 = true :=
  numericU257 Numeric.ok_17_257_a4 Numeric.ok_17_257_a3 Numeric.ok_17_257_b4 Numeric.ok_17_257_b3
private theorem mean17_258 : core data17 dataPacked17 258 = true :=
  numericU258 Numeric.ok_17_258_a4 Numeric.ok_17_258_a3 Numeric.ok_17_258_b4 Numeric.ok_17_258_b3
private theorem mean17_259 : core data17 dataPacked17 259 = true :=
  numericU259 Numeric.ok_17_259_a4 Numeric.ok_17_259_a3 Numeric.ok_17_259_b4 Numeric.ok_17_259_b3
private theorem mean17_260 : core data17 dataPacked17 260 = true :=
  numericU260 Numeric.ok_17_260_a4 Numeric.ok_17_260_a3 Numeric.ok_17_260_b4 Numeric.ok_17_260_b3
private theorem mean17_261 : core data17 dataPacked17 261 = true :=
  numericU261 Numeric.ok_17_261_a4 Numeric.ok_17_261_a3 Numeric.ok_17_261_b4 Numeric.ok_17_261_b3
private theorem mean17_262 : core data17 dataPacked17 262 = true :=
  numericU262 Numeric.ok_17_262_a4 Numeric.ok_17_262_a3 Numeric.ok_17_262_b4 Numeric.ok_17_262_b3
private theorem mean17_263 : core data17 dataPacked17 263 = true :=
  numericU263 Numeric.ok_17_263_a4 Numeric.ok_17_263_a3 Numeric.ok_17_263_b4 Numeric.ok_17_263_b3

theorem spanE17V256 : Segment data17 dataPacked17 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean17_256)
  (single mean17_257))
  (join 258 1 1
  (single mean17_258)
  (single mean17_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean17_260)
  (single mean17_261))
  (join 262 1 1
  (single mean17_262)
  (single mean17_263))))

private theorem mean17_264 : core data17 dataPacked17 264 = true :=
  numericU264 Numeric.ok_17_264_a4 Numeric.ok_17_264_a3 Numeric.ok_17_264_b4 Numeric.ok_17_264_b3
private theorem mean17_265 : core data17 dataPacked17 265 = true :=
  numericU265 Numeric.ok_17_265_a4 Numeric.ok_17_265_a3 Numeric.ok_17_265_b4 Numeric.ok_17_265_b3
private theorem mean17_266 : core data17 dataPacked17 266 = true :=
  numericU266 Numeric.ok_17_266_a4 Numeric.ok_17_266_a3 Numeric.ok_17_266_b4 Numeric.ok_17_266_b3
private theorem mean17_267 : core data17 dataPacked17 267 = true :=
  numericU267 Numeric.ok_17_267_a4 Numeric.ok_17_267_a3 Numeric.ok_17_267_b4 Numeric.ok_17_267_b3
private theorem mean17_268 : core data17 dataPacked17 268 = true :=
  numericU268 Numeric.ok_17_268_a4 Numeric.ok_17_268_a3 Numeric.ok_17_268_b4 Numeric.ok_17_268_b3
private theorem mean17_269 : core data17 dataPacked17 269 = true :=
  numericU269 Numeric.ok_17_269_a4 Numeric.ok_17_269_a3 Numeric.ok_17_269_b4 Numeric.ok_17_269_b3
private theorem mean17_270 : core data17 dataPacked17 270 = true :=
  numericU270 Numeric.ok_17_270_a4 Numeric.ok_17_270_a3 Numeric.ok_17_270_b4 Numeric.ok_17_270_b3
private theorem mean17_271 : core data17 dataPacked17 271 = true :=
  numericU271 Numeric.ok_17_271_a4 Numeric.ok_17_271_a3 Numeric.ok_17_271_b4 Numeric.ok_17_271_b3

theorem spanE17V264 : Segment data17 dataPacked17 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean17_264)
  (single mean17_265))
  (join 266 1 1
  (single mean17_266)
  (single mean17_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean17_268)
  (single mean17_269))
  (join 270 1 1
  (single mean17_270)
  (single mean17_271))))

private theorem mean17_272 : core data17 dataPacked17 272 = true :=
  numericU272 Numeric.ok_17_272_a4 Numeric.ok_17_272_a3 Numeric.ok_17_272_b4 Numeric.ok_17_272_b3
private theorem mean17_273 : core data17 dataPacked17 273 = true :=
  numericU273 Numeric.ok_17_273_a4 Numeric.ok_17_273_a3 Numeric.ok_17_273_b4 Numeric.ok_17_273_b3
private theorem mean17_274 : core data17 dataPacked17 274 = true :=
  numericU274 Numeric.ok_17_274_a4 Numeric.ok_17_274_a3 Numeric.ok_17_274_b4 Numeric.ok_17_274_b3
private theorem mean17_275 : core data17 dataPacked17 275 = true :=
  numericU275 Numeric.ok_17_275_a4 Numeric.ok_17_275_a3 Numeric.ok_17_275_b4 Numeric.ok_17_275_b3
private theorem mean17_276 : core data17 dataPacked17 276 = true :=
  numericU276 Numeric.ok_17_276_a4 Numeric.ok_17_276_a3 Numeric.ok_17_276_b4 Numeric.ok_17_276_b3
private theorem mean17_277 : core data17 dataPacked17 277 = true :=
  numericU277 Numeric.ok_17_277_a4 Numeric.ok_17_277_a3 Numeric.ok_17_277_b4 Numeric.ok_17_277_b3
private theorem mean17_278 : core data17 dataPacked17 278 = true :=
  numericU278 Numeric.ok_17_278_a4 Numeric.ok_17_278_a3 Numeric.ok_17_278_b4 Numeric.ok_17_278_b3
private theorem mean17_279 : core data17 dataPacked17 279 = true :=
  numericU279 Numeric.ok_17_279_a4 Numeric.ok_17_279_a3 Numeric.ok_17_279_b4 Numeric.ok_17_279_b3

theorem spanE17V272 : Segment data17 dataPacked17 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean17_272)
  (single mean17_273))
  (join 274 1 1
  (single mean17_274)
  (single mean17_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean17_276)
  (single mean17_277))
  (join 278 1 1
  (single mean17_278)
  (single mean17_279))))

private theorem mean17_280 : core data17 dataPacked17 280 = true :=
  numericU280 Numeric.ok_17_280_a4 Numeric.ok_17_280_a3 Numeric.ok_17_280_b4 Numeric.ok_17_280_b3
private theorem mean17_281 : core data17 dataPacked17 281 = true :=
  numericU281 Numeric.ok_17_281_a4 Numeric.ok_17_281_a3 Numeric.ok_17_281_b4 Numeric.ok_17_281_b3
private theorem mean17_282 : core data17 dataPacked17 282 = true :=
  numericU282 Numeric.ok_17_282_a4 Numeric.ok_17_282_a3 Numeric.ok_17_282_b4 Numeric.ok_17_282_b3
private theorem mean17_283 : core data17 dataPacked17 283 = true :=
  numericU283 Numeric.ok_17_283_a4 Numeric.ok_17_283_a3 Numeric.ok_17_283_b4 Numeric.ok_17_283_b3
private theorem mean17_284 : core data17 dataPacked17 284 = true :=
  numericU284 Numeric.ok_17_284_a4 Numeric.ok_17_284_a3 Numeric.ok_17_284_b4 Numeric.ok_17_284_b3
private theorem mean17_285 : core data17 dataPacked17 285 = true :=
  numericU285 Numeric.ok_17_285_a4 Numeric.ok_17_285_a3 Numeric.ok_17_285_b4 Numeric.ok_17_285_b3
private theorem mean17_286 : core data17 dataPacked17 286 = true :=
  numericU286 Numeric.ok_17_286_a4 Numeric.ok_17_286_a3 Numeric.ok_17_286_b4 Numeric.ok_17_286_b3
private theorem mean17_287 : core data17 dataPacked17 287 = true :=
  numericU287 Numeric.ok_17_287_a4 Numeric.ok_17_287_a3 Numeric.ok_17_287_b4 Numeric.ok_17_287_b3

theorem spanE17V280 : Segment data17 dataPacked17 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean17_280)
  (single mean17_281))
  (join 282 1 1
  (single mean17_282)
  (single mean17_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean17_284)
  (single mean17_285))
  (join 286 1 1
  (single mean17_286)
  (single mean17_287))))

private theorem mean17_288 : core data17 dataPacked17 288 = true :=
  numericU288 Numeric.ok_17_288_a4 Numeric.ok_17_288_a3 Numeric.ok_17_288_b4 Numeric.ok_17_288_b3
private theorem mean17_289 : core data17 dataPacked17 289 = true :=
  numericU289 Numeric.ok_17_289_a4 Numeric.ok_17_289_a3 Numeric.ok_17_289_b4 Numeric.ok_17_289_b3
private theorem mean17_290 : core data17 dataPacked17 290 = true :=
  numericU290 Numeric.ok_17_290_a4 Numeric.ok_17_290_a3 Numeric.ok_17_290_b4 Numeric.ok_17_290_b3
private theorem mean17_291 : core data17 dataPacked17 291 = true :=
  numericU291 Numeric.ok_17_291_a4 Numeric.ok_17_291_a3 Numeric.ok_17_291_b4 Numeric.ok_17_291_b3
private theorem mean17_292 : core data17 dataPacked17 292 = true :=
  numericU292 Numeric.ok_17_292_a4 Numeric.ok_17_292_a3 Numeric.ok_17_292_b4 Numeric.ok_17_292_b3
private theorem mean17_293 : core data17 dataPacked17 293 = true :=
  numericU293 Numeric.ok_17_293_a4 Numeric.ok_17_293_a3 Numeric.ok_17_293_b4 Numeric.ok_17_293_b3
private theorem mean17_294 : core data17 dataPacked17 294 = true :=
  numericU294 Numeric.ok_17_294_a4 Numeric.ok_17_294_a3 Numeric.ok_17_294_b4 Numeric.ok_17_294_b3
private theorem mean17_295 : core data17 dataPacked17 295 = true :=
  numericU295 Numeric.ok_17_295_a4 Numeric.ok_17_295_a3 Numeric.ok_17_295_b4 Numeric.ok_17_295_b3

theorem spanE17V288 : Segment data17 dataPacked17 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean17_288)
  (single mean17_289))
  (join 290 1 1
  (single mean17_290)
  (single mean17_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean17_292)
  (single mean17_293))
  (join 294 1 1
  (single mean17_294)
  (single mean17_295))))

private theorem mean17_296 : core data17 dataPacked17 296 = true :=
  numericU296 Numeric.ok_17_296_a4 Numeric.ok_17_296_a3 Numeric.ok_17_296_b4 Numeric.ok_17_296_b3
private theorem mean17_297 : core data17 dataPacked17 297 = true :=
  numericU297 Numeric.ok_17_297_a4 Numeric.ok_17_297_a3 Numeric.ok_17_297_b4 Numeric.ok_17_297_b3
private theorem mean17_298 : core data17 dataPacked17 298 = true :=
  numericU298 Numeric.ok_17_298_a4 Numeric.ok_17_298_a3 Numeric.ok_17_298_b4 Numeric.ok_17_298_b3
private theorem mean17_299 : core data17 dataPacked17 299 = true :=
  numericU299 Numeric.ok_17_299_a4 Numeric.ok_17_299_a3 Numeric.ok_17_299_b4 Numeric.ok_17_299_b3
private theorem mean17_300 : core data17 dataPacked17 300 = true :=
  numericU300 Numeric.ok_17_300_a4 Numeric.ok_17_300_b4

theorem spanE17V296 : Segment data17 dataPacked17 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean17_296)
  (single mean17_297))
  (join 298 1 2
  (single mean17_298)
  (join 299 1 1
  (single mean17_299)
  (single mean17_300))))


end Reservations.Exterior.CertKernel.Ultra
