import Reservations.UltraData16
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E16V176
import Reservations.Numeric.E16V184
import Reservations.Numeric.E16V192
import Reservations.Numeric.E16V200
import Reservations.Numeric.E16V208
import Reservations.Numeric.E16V216
import Reservations.Numeric.E16V224
import Reservations.Numeric.E16V232
import Reservations.Numeric.E16V240
import Reservations.Numeric.E16V248
import Reservations.Numeric.E16V256
import Reservations.Numeric.E16V264
import Reservations.Numeric.E16V272
import Reservations.Numeric.E16V280
import Reservations.Numeric.E16V288
import Reservations.Numeric.E16V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean16_176 : core data16 dataPacked16 176 = true :=
  numericU176 Numeric.ok_16_176_a4 Numeric.ok_16_176_a3 Numeric.ok_16_176_a2 Numeric.ok_16_176_b4 Numeric.ok_16_176_b3 Numeric.ok_16_176_b2
private theorem mean16_177 : core data16 dataPacked16 177 = true :=
  numericU177 Numeric.ok_16_177_a4 Numeric.ok_16_177_a3 Numeric.ok_16_177_a2 Numeric.ok_16_177_b4 Numeric.ok_16_177_b3 Numeric.ok_16_177_b2
private theorem mean16_178 : core data16 dataPacked16 178 = true :=
  numericU178 Numeric.ok_16_178_a4 Numeric.ok_16_178_a3 Numeric.ok_16_178_a2 Numeric.ok_16_178_b4 Numeric.ok_16_178_b3 Numeric.ok_16_178_b2
private theorem mean16_179 : core data16 dataPacked16 179 = true :=
  numericU179 Numeric.ok_16_179_a4 Numeric.ok_16_179_a3 Numeric.ok_16_179_a2 Numeric.ok_16_179_b4 Numeric.ok_16_179_b3 Numeric.ok_16_179_b2
private theorem mean16_180 : core data16 dataPacked16 180 = true :=
  numericU180 Numeric.ok_16_180_a4 Numeric.ok_16_180_a3 Numeric.ok_16_180_a2 Numeric.ok_16_180_b4 Numeric.ok_16_180_b3 Numeric.ok_16_180_b2
private theorem mean16_181 : core data16 dataPacked16 181 = true :=
  numericU181 Numeric.ok_16_181_a4 Numeric.ok_16_181_a3 Numeric.ok_16_181_a2 Numeric.ok_16_181_b4 Numeric.ok_16_181_b3 Numeric.ok_16_181_b2
private theorem mean16_182 : core data16 dataPacked16 182 = true :=
  numericU182 Numeric.ok_16_182_a4 Numeric.ok_16_182_a3 Numeric.ok_16_182_a2 Numeric.ok_16_182_b4 Numeric.ok_16_182_b3 Numeric.ok_16_182_b2
private theorem mean16_183 : core data16 dataPacked16 183 = true :=
  numericU183 Numeric.ok_16_183_a4 Numeric.ok_16_183_a3 Numeric.ok_16_183_a2 Numeric.ok_16_183_b4 Numeric.ok_16_183_b3 Numeric.ok_16_183_b2

theorem spanE16V176 : Segment data16 dataPacked16 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean16_176)
  (single mean16_177))
  (join 178 1 1
  (single mean16_178)
  (single mean16_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean16_180)
  (single mean16_181))
  (join 182 1 1
  (single mean16_182)
  (single mean16_183))))

private theorem mean16_184 : core data16 dataPacked16 184 = true :=
  numericU184 Numeric.ok_16_184_a4 Numeric.ok_16_184_a3 Numeric.ok_16_184_a2 Numeric.ok_16_184_b4 Numeric.ok_16_184_b3 Numeric.ok_16_184_b2
private theorem mean16_185 : core data16 dataPacked16 185 = true :=
  numericU185 Numeric.ok_16_185_a4 Numeric.ok_16_185_a3 Numeric.ok_16_185_a2 Numeric.ok_16_185_b4 Numeric.ok_16_185_b3 Numeric.ok_16_185_b2
private theorem mean16_186 : core data16 dataPacked16 186 = true :=
  numericU186 Numeric.ok_16_186_a4 Numeric.ok_16_186_a3 Numeric.ok_16_186_a2 Numeric.ok_16_186_b4 Numeric.ok_16_186_b3 Numeric.ok_16_186_b2
private theorem mean16_187 : core data16 dataPacked16 187 = true :=
  numericU187 Numeric.ok_16_187_a4 Numeric.ok_16_187_a3 Numeric.ok_16_187_a2 Numeric.ok_16_187_b4 Numeric.ok_16_187_b3 Numeric.ok_16_187_b2
private theorem mean16_188 : core data16 dataPacked16 188 = true :=
  numericU188 Numeric.ok_16_188_a4 Numeric.ok_16_188_a3 Numeric.ok_16_188_a2 Numeric.ok_16_188_b4 Numeric.ok_16_188_b3 Numeric.ok_16_188_b2
private theorem mean16_189 : core data16 dataPacked16 189 = true :=
  numericU189 Numeric.ok_16_189_a4 Numeric.ok_16_189_a3 Numeric.ok_16_189_a2 Numeric.ok_16_189_b4 Numeric.ok_16_189_b3 Numeric.ok_16_189_b2
private theorem mean16_190 : core data16 dataPacked16 190 = true :=
  numericU190 Numeric.ok_16_190_a4 Numeric.ok_16_190_a3 Numeric.ok_16_190_a2 Numeric.ok_16_190_b4 Numeric.ok_16_190_b3 Numeric.ok_16_190_b2
private theorem mean16_191 : core data16 dataPacked16 191 = true :=
  numericU191 Numeric.ok_16_191_a4 Numeric.ok_16_191_a3 Numeric.ok_16_191_a2 Numeric.ok_16_191_b4 Numeric.ok_16_191_b3 Numeric.ok_16_191_b2

theorem spanE16V184 : Segment data16 dataPacked16 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean16_184)
  (single mean16_185))
  (join 186 1 1
  (single mean16_186)
  (single mean16_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean16_188)
  (single mean16_189))
  (join 190 1 1
  (single mean16_190)
  (single mean16_191))))

private theorem mean16_192 : core data16 dataPacked16 192 = true :=
  numericU192 Numeric.ok_16_192_a4 Numeric.ok_16_192_a3 Numeric.ok_16_192_a2 Numeric.ok_16_192_b4 Numeric.ok_16_192_b3 Numeric.ok_16_192_b2
private theorem mean16_193 : core data16 dataPacked16 193 = true :=
  numericU193 Numeric.ok_16_193_a4 Numeric.ok_16_193_a3 Numeric.ok_16_193_a2 Numeric.ok_16_193_b4 Numeric.ok_16_193_b3 Numeric.ok_16_193_b2
private theorem mean16_194 : core data16 dataPacked16 194 = true :=
  numericU194 Numeric.ok_16_194_a4 Numeric.ok_16_194_a3 Numeric.ok_16_194_a2 Numeric.ok_16_194_b4 Numeric.ok_16_194_b3 Numeric.ok_16_194_b2
private theorem mean16_195 : core data16 dataPacked16 195 = true :=
  numericU195 Numeric.ok_16_195_a4 Numeric.ok_16_195_a3 Numeric.ok_16_195_a2 Numeric.ok_16_195_b4 Numeric.ok_16_195_b3 Numeric.ok_16_195_b2
private theorem mean16_196 : core data16 dataPacked16 196 = true :=
  numericU196 Numeric.ok_16_196_a4 Numeric.ok_16_196_a3 Numeric.ok_16_196_a2 Numeric.ok_16_196_b4 Numeric.ok_16_196_b3 Numeric.ok_16_196_b2
private theorem mean16_197 : core data16 dataPacked16 197 = true :=
  numericU197 Numeric.ok_16_197_a4 Numeric.ok_16_197_a3 Numeric.ok_16_197_a2 Numeric.ok_16_197_b4 Numeric.ok_16_197_b3 Numeric.ok_16_197_b2
private theorem mean16_198 : core data16 dataPacked16 198 = true :=
  numericU198 Numeric.ok_16_198_a4 Numeric.ok_16_198_a3 Numeric.ok_16_198_a2 Numeric.ok_16_198_b4 Numeric.ok_16_198_b3 Numeric.ok_16_198_b2
private theorem mean16_199 : core data16 dataPacked16 199 = true :=
  numericU199 Numeric.ok_16_199_a4 Numeric.ok_16_199_a3 Numeric.ok_16_199_a2 Numeric.ok_16_199_b4 Numeric.ok_16_199_b3 Numeric.ok_16_199_b2

theorem spanE16V192 : Segment data16 dataPacked16 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean16_192)
  (single mean16_193))
  (join 194 1 1
  (single mean16_194)
  (single mean16_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean16_196)
  (single mean16_197))
  (join 198 1 1
  (single mean16_198)
  (single mean16_199))))

private theorem mean16_200 : core data16 dataPacked16 200 = true :=
  numericU200 Numeric.ok_16_200_a4 Numeric.ok_16_200_a3 Numeric.ok_16_200_b4 Numeric.ok_16_200_b3
private theorem mean16_201 : core data16 dataPacked16 201 = true :=
  numericU201 Numeric.ok_16_201_a4 Numeric.ok_16_201_a3 Numeric.ok_16_201_b4 Numeric.ok_16_201_b3
private theorem mean16_202 : core data16 dataPacked16 202 = true :=
  numericU202 Numeric.ok_16_202_a4 Numeric.ok_16_202_a3 Numeric.ok_16_202_b4 Numeric.ok_16_202_b3
private theorem mean16_203 : core data16 dataPacked16 203 = true :=
  numericU203 Numeric.ok_16_203_a4 Numeric.ok_16_203_a3 Numeric.ok_16_203_b4 Numeric.ok_16_203_b3
private theorem mean16_204 : core data16 dataPacked16 204 = true :=
  numericU204 Numeric.ok_16_204_a4 Numeric.ok_16_204_a3 Numeric.ok_16_204_b4 Numeric.ok_16_204_b3
private theorem mean16_205 : core data16 dataPacked16 205 = true :=
  numericU205 Numeric.ok_16_205_a4 Numeric.ok_16_205_a3 Numeric.ok_16_205_b4 Numeric.ok_16_205_b3
private theorem mean16_206 : core data16 dataPacked16 206 = true :=
  numericU206 Numeric.ok_16_206_a4 Numeric.ok_16_206_a3 Numeric.ok_16_206_b4 Numeric.ok_16_206_b3
private theorem mean16_207 : core data16 dataPacked16 207 = true :=
  numericU207 Numeric.ok_16_207_a4 Numeric.ok_16_207_a3 Numeric.ok_16_207_b4 Numeric.ok_16_207_b3

theorem spanE16V200 : Segment data16 dataPacked16 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean16_200)
  (single mean16_201))
  (join 202 1 1
  (single mean16_202)
  (single mean16_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean16_204)
  (single mean16_205))
  (join 206 1 1
  (single mean16_206)
  (single mean16_207))))

private theorem mean16_208 : core data16 dataPacked16 208 = true :=
  numericU208 Numeric.ok_16_208_a4 Numeric.ok_16_208_a3 Numeric.ok_16_208_b4 Numeric.ok_16_208_b3
private theorem mean16_209 : core data16 dataPacked16 209 = true :=
  numericU209 Numeric.ok_16_209_a4 Numeric.ok_16_209_a3 Numeric.ok_16_209_b4 Numeric.ok_16_209_b3
private theorem mean16_210 : core data16 dataPacked16 210 = true :=
  numericU210 Numeric.ok_16_210_a4 Numeric.ok_16_210_a3 Numeric.ok_16_210_b4 Numeric.ok_16_210_b3
private theorem mean16_211 : core data16 dataPacked16 211 = true :=
  numericU211 Numeric.ok_16_211_a4 Numeric.ok_16_211_a3 Numeric.ok_16_211_b4 Numeric.ok_16_211_b3
private theorem mean16_212 : core data16 dataPacked16 212 = true :=
  numericU212 Numeric.ok_16_212_a4 Numeric.ok_16_212_a3 Numeric.ok_16_212_b4 Numeric.ok_16_212_b3
private theorem mean16_213 : core data16 dataPacked16 213 = true :=
  numericU213 Numeric.ok_16_213_a4 Numeric.ok_16_213_a3 Numeric.ok_16_213_b4 Numeric.ok_16_213_b3
private theorem mean16_214 : core data16 dataPacked16 214 = true :=
  numericU214 Numeric.ok_16_214_a4 Numeric.ok_16_214_a3 Numeric.ok_16_214_b4 Numeric.ok_16_214_b3
private theorem mean16_215 : core data16 dataPacked16 215 = true :=
  numericU215 Numeric.ok_16_215_a4 Numeric.ok_16_215_a3 Numeric.ok_16_215_b4 Numeric.ok_16_215_b3

theorem spanE16V208 : Segment data16 dataPacked16 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean16_208)
  (single mean16_209))
  (join 210 1 1
  (single mean16_210)
  (single mean16_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean16_212)
  (single mean16_213))
  (join 214 1 1
  (single mean16_214)
  (single mean16_215))))

private theorem mean16_216 : core data16 dataPacked16 216 = true :=
  numericU216 Numeric.ok_16_216_a4 Numeric.ok_16_216_a3 Numeric.ok_16_216_b4 Numeric.ok_16_216_b3
private theorem mean16_217 : core data16 dataPacked16 217 = true :=
  numericU217 Numeric.ok_16_217_a4 Numeric.ok_16_217_a3 Numeric.ok_16_217_b4 Numeric.ok_16_217_b3
private theorem mean16_218 : core data16 dataPacked16 218 = true :=
  numericU218 Numeric.ok_16_218_a4 Numeric.ok_16_218_a3 Numeric.ok_16_218_b4 Numeric.ok_16_218_b3
private theorem mean16_219 : core data16 dataPacked16 219 = true :=
  numericU219 Numeric.ok_16_219_a4 Numeric.ok_16_219_a3 Numeric.ok_16_219_b4 Numeric.ok_16_219_b3
private theorem mean16_220 : core data16 dataPacked16 220 = true :=
  numericU220 Numeric.ok_16_220_a4 Numeric.ok_16_220_a3 Numeric.ok_16_220_b4 Numeric.ok_16_220_b3
private theorem mean16_221 : core data16 dataPacked16 221 = true :=
  numericU221 Numeric.ok_16_221_a4 Numeric.ok_16_221_a3 Numeric.ok_16_221_b4 Numeric.ok_16_221_b3
private theorem mean16_222 : core data16 dataPacked16 222 = true :=
  numericU222 Numeric.ok_16_222_a4 Numeric.ok_16_222_a3 Numeric.ok_16_222_b4 Numeric.ok_16_222_b3
private theorem mean16_223 : core data16 dataPacked16 223 = true :=
  numericU223 Numeric.ok_16_223_a4 Numeric.ok_16_223_a3 Numeric.ok_16_223_b4 Numeric.ok_16_223_b3

theorem spanE16V216 : Segment data16 dataPacked16 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean16_216)
  (single mean16_217))
  (join 218 1 1
  (single mean16_218)
  (single mean16_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean16_220)
  (single mean16_221))
  (join 222 1 1
  (single mean16_222)
  (single mean16_223))))

private theorem mean16_224 : core data16 dataPacked16 224 = true :=
  numericU224 Numeric.ok_16_224_a4 Numeric.ok_16_224_a3 Numeric.ok_16_224_b4 Numeric.ok_16_224_b3
private theorem mean16_225 : core data16 dataPacked16 225 = true :=
  numericU225 Numeric.ok_16_225_a4 Numeric.ok_16_225_a3 Numeric.ok_16_225_b4 Numeric.ok_16_225_b3
private theorem mean16_226 : core data16 dataPacked16 226 = true :=
  numericU226 Numeric.ok_16_226_a4 Numeric.ok_16_226_a3 Numeric.ok_16_226_b4 Numeric.ok_16_226_b3
private theorem mean16_227 : core data16 dataPacked16 227 = true :=
  numericU227 Numeric.ok_16_227_a4 Numeric.ok_16_227_a3 Numeric.ok_16_227_b4 Numeric.ok_16_227_b3
private theorem mean16_228 : core data16 dataPacked16 228 = true :=
  numericU228 Numeric.ok_16_228_a4 Numeric.ok_16_228_a3 Numeric.ok_16_228_b4 Numeric.ok_16_228_b3
private theorem mean16_229 : core data16 dataPacked16 229 = true :=
  numericU229 Numeric.ok_16_229_a4 Numeric.ok_16_229_a3 Numeric.ok_16_229_b4 Numeric.ok_16_229_b3
private theorem mean16_230 : core data16 dataPacked16 230 = true :=
  numericU230 Numeric.ok_16_230_a4 Numeric.ok_16_230_a3 Numeric.ok_16_230_b4 Numeric.ok_16_230_b3
private theorem mean16_231 : core data16 dataPacked16 231 = true :=
  numericU231 Numeric.ok_16_231_a4 Numeric.ok_16_231_a3 Numeric.ok_16_231_b4 Numeric.ok_16_231_b3

theorem spanE16V224 : Segment data16 dataPacked16 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean16_224)
  (single mean16_225))
  (join 226 1 1
  (single mean16_226)
  (single mean16_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean16_228)
  (single mean16_229))
  (join 230 1 1
  (single mean16_230)
  (single mean16_231))))

private theorem mean16_232 : core data16 dataPacked16 232 = true :=
  numericU232 Numeric.ok_16_232_a4 Numeric.ok_16_232_a3 Numeric.ok_16_232_b4 Numeric.ok_16_232_b3
private theorem mean16_233 : core data16 dataPacked16 233 = true :=
  numericU233 Numeric.ok_16_233_a4 Numeric.ok_16_233_a3 Numeric.ok_16_233_b4 Numeric.ok_16_233_b3
private theorem mean16_234 : core data16 dataPacked16 234 = true :=
  numericU234 Numeric.ok_16_234_a4 Numeric.ok_16_234_a3 Numeric.ok_16_234_b4 Numeric.ok_16_234_b3
private theorem mean16_235 : core data16 dataPacked16 235 = true :=
  numericU235 Numeric.ok_16_235_a4 Numeric.ok_16_235_a3 Numeric.ok_16_235_b4 Numeric.ok_16_235_b3
private theorem mean16_236 : core data16 dataPacked16 236 = true :=
  numericU236 Numeric.ok_16_236_a4 Numeric.ok_16_236_a3 Numeric.ok_16_236_b4 Numeric.ok_16_236_b3
private theorem mean16_237 : core data16 dataPacked16 237 = true :=
  numericU237 Numeric.ok_16_237_a4 Numeric.ok_16_237_a3 Numeric.ok_16_237_b4 Numeric.ok_16_237_b3
private theorem mean16_238 : core data16 dataPacked16 238 = true :=
  numericU238 Numeric.ok_16_238_a4 Numeric.ok_16_238_a3 Numeric.ok_16_238_b4 Numeric.ok_16_238_b3
private theorem mean16_239 : core data16 dataPacked16 239 = true :=
  numericU239 Numeric.ok_16_239_a4 Numeric.ok_16_239_a3 Numeric.ok_16_239_b4 Numeric.ok_16_239_b3

theorem spanE16V232 : Segment data16 dataPacked16 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean16_232)
  (single mean16_233))
  (join 234 1 1
  (single mean16_234)
  (single mean16_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean16_236)
  (single mean16_237))
  (join 238 1 1
  (single mean16_238)
  (single mean16_239))))

private theorem mean16_240 : core data16 dataPacked16 240 = true :=
  numericU240 Numeric.ok_16_240_a4 Numeric.ok_16_240_a3 Numeric.ok_16_240_b4 Numeric.ok_16_240_b3
private theorem mean16_241 : core data16 dataPacked16 241 = true :=
  numericU241 Numeric.ok_16_241_a4 Numeric.ok_16_241_a3 Numeric.ok_16_241_b4 Numeric.ok_16_241_b3
private theorem mean16_242 : core data16 dataPacked16 242 = true :=
  numericU242 Numeric.ok_16_242_a4 Numeric.ok_16_242_a3 Numeric.ok_16_242_b4 Numeric.ok_16_242_b3
private theorem mean16_243 : core data16 dataPacked16 243 = true :=
  numericU243 Numeric.ok_16_243_a4 Numeric.ok_16_243_a3 Numeric.ok_16_243_b4 Numeric.ok_16_243_b3
private theorem mean16_244 : core data16 dataPacked16 244 = true :=
  numericU244 Numeric.ok_16_244_a4 Numeric.ok_16_244_a3 Numeric.ok_16_244_b4 Numeric.ok_16_244_b3
private theorem mean16_245 : core data16 dataPacked16 245 = true :=
  numericU245 Numeric.ok_16_245_a4 Numeric.ok_16_245_a3 Numeric.ok_16_245_b4 Numeric.ok_16_245_b3
private theorem mean16_246 : core data16 dataPacked16 246 = true :=
  numericU246 Numeric.ok_16_246_a4 Numeric.ok_16_246_a3 Numeric.ok_16_246_b4 Numeric.ok_16_246_b3
private theorem mean16_247 : core data16 dataPacked16 247 = true :=
  numericU247 Numeric.ok_16_247_a4 Numeric.ok_16_247_a3 Numeric.ok_16_247_b4 Numeric.ok_16_247_b3

theorem spanE16V240 : Segment data16 dataPacked16 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean16_240)
  (single mean16_241))
  (join 242 1 1
  (single mean16_242)
  (single mean16_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean16_244)
  (single mean16_245))
  (join 246 1 1
  (single mean16_246)
  (single mean16_247))))

private theorem mean16_248 : core data16 dataPacked16 248 = true :=
  numericU248 Numeric.ok_16_248_a4 Numeric.ok_16_248_a3 Numeric.ok_16_248_b4 Numeric.ok_16_248_b3
private theorem mean16_249 : core data16 dataPacked16 249 = true :=
  numericU249 Numeric.ok_16_249_a4 Numeric.ok_16_249_a3 Numeric.ok_16_249_b4 Numeric.ok_16_249_b3
private theorem mean16_250 : core data16 dataPacked16 250 = true :=
  numericU250 Numeric.ok_16_250_a4 Numeric.ok_16_250_a3 Numeric.ok_16_250_b4 Numeric.ok_16_250_b3
private theorem mean16_251 : core data16 dataPacked16 251 = true :=
  numericU251 Numeric.ok_16_251_a4 Numeric.ok_16_251_a3 Numeric.ok_16_251_b4 Numeric.ok_16_251_b3
private theorem mean16_252 : core data16 dataPacked16 252 = true :=
  numericU252 Numeric.ok_16_252_a4 Numeric.ok_16_252_a3 Numeric.ok_16_252_b4 Numeric.ok_16_252_b3
private theorem mean16_253 : core data16 dataPacked16 253 = true :=
  numericU253 Numeric.ok_16_253_a4 Numeric.ok_16_253_a3 Numeric.ok_16_253_b4 Numeric.ok_16_253_b3
private theorem mean16_254 : core data16 dataPacked16 254 = true :=
  numericU254 Numeric.ok_16_254_a4 Numeric.ok_16_254_a3 Numeric.ok_16_254_b4 Numeric.ok_16_254_b3
private theorem mean16_255 : core data16 dataPacked16 255 = true :=
  numericU255 Numeric.ok_16_255_a4 Numeric.ok_16_255_a3 Numeric.ok_16_255_b4 Numeric.ok_16_255_b3

theorem spanE16V248 : Segment data16 dataPacked16 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean16_248)
  (single mean16_249))
  (join 250 1 1
  (single mean16_250)
  (single mean16_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean16_252)
  (single mean16_253))
  (join 254 1 1
  (single mean16_254)
  (single mean16_255))))

private theorem mean16_256 : core data16 dataPacked16 256 = true :=
  numericU256 Numeric.ok_16_256_a4 Numeric.ok_16_256_a3 Numeric.ok_16_256_b4 Numeric.ok_16_256_b3
private theorem mean16_257 : core data16 dataPacked16 257 = true :=
  numericU257 Numeric.ok_16_257_a4 Numeric.ok_16_257_a3 Numeric.ok_16_257_b4 Numeric.ok_16_257_b3
private theorem mean16_258 : core data16 dataPacked16 258 = true :=
  numericU258 Numeric.ok_16_258_a4 Numeric.ok_16_258_a3 Numeric.ok_16_258_b4 Numeric.ok_16_258_b3
private theorem mean16_259 : core data16 dataPacked16 259 = true :=
  numericU259 Numeric.ok_16_259_a4 Numeric.ok_16_259_a3 Numeric.ok_16_259_b4 Numeric.ok_16_259_b3
private theorem mean16_260 : core data16 dataPacked16 260 = true :=
  numericU260 Numeric.ok_16_260_a4 Numeric.ok_16_260_a3 Numeric.ok_16_260_b4 Numeric.ok_16_260_b3
private theorem mean16_261 : core data16 dataPacked16 261 = true :=
  numericU261 Numeric.ok_16_261_a4 Numeric.ok_16_261_a3 Numeric.ok_16_261_b4 Numeric.ok_16_261_b3
private theorem mean16_262 : core data16 dataPacked16 262 = true :=
  numericU262 Numeric.ok_16_262_a4 Numeric.ok_16_262_a3 Numeric.ok_16_262_b4 Numeric.ok_16_262_b3
private theorem mean16_263 : core data16 dataPacked16 263 = true :=
  numericU263 Numeric.ok_16_263_a4 Numeric.ok_16_263_a3 Numeric.ok_16_263_b4 Numeric.ok_16_263_b3

theorem spanE16V256 : Segment data16 dataPacked16 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean16_256)
  (single mean16_257))
  (join 258 1 1
  (single mean16_258)
  (single mean16_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean16_260)
  (single mean16_261))
  (join 262 1 1
  (single mean16_262)
  (single mean16_263))))

private theorem mean16_264 : core data16 dataPacked16 264 = true :=
  numericU264 Numeric.ok_16_264_a4 Numeric.ok_16_264_a3 Numeric.ok_16_264_b4 Numeric.ok_16_264_b3
private theorem mean16_265 : core data16 dataPacked16 265 = true :=
  numericU265 Numeric.ok_16_265_a4 Numeric.ok_16_265_a3 Numeric.ok_16_265_b4 Numeric.ok_16_265_b3
private theorem mean16_266 : core data16 dataPacked16 266 = true :=
  numericU266 Numeric.ok_16_266_a4 Numeric.ok_16_266_a3 Numeric.ok_16_266_b4 Numeric.ok_16_266_b3
private theorem mean16_267 : core data16 dataPacked16 267 = true :=
  numericU267 Numeric.ok_16_267_a4 Numeric.ok_16_267_a3 Numeric.ok_16_267_b4 Numeric.ok_16_267_b3
private theorem mean16_268 : core data16 dataPacked16 268 = true :=
  numericU268 Numeric.ok_16_268_a4 Numeric.ok_16_268_a3 Numeric.ok_16_268_b4 Numeric.ok_16_268_b3
private theorem mean16_269 : core data16 dataPacked16 269 = true :=
  numericU269 Numeric.ok_16_269_a4 Numeric.ok_16_269_a3 Numeric.ok_16_269_b4 Numeric.ok_16_269_b3
private theorem mean16_270 : core data16 dataPacked16 270 = true :=
  numericU270 Numeric.ok_16_270_a4 Numeric.ok_16_270_a3 Numeric.ok_16_270_b4 Numeric.ok_16_270_b3
private theorem mean16_271 : core data16 dataPacked16 271 = true :=
  numericU271 Numeric.ok_16_271_a4 Numeric.ok_16_271_a3 Numeric.ok_16_271_b4 Numeric.ok_16_271_b3

theorem spanE16V264 : Segment data16 dataPacked16 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean16_264)
  (single mean16_265))
  (join 266 1 1
  (single mean16_266)
  (single mean16_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean16_268)
  (single mean16_269))
  (join 270 1 1
  (single mean16_270)
  (single mean16_271))))

private theorem mean16_272 : core data16 dataPacked16 272 = true :=
  numericU272 Numeric.ok_16_272_a4 Numeric.ok_16_272_a3 Numeric.ok_16_272_b4 Numeric.ok_16_272_b3
private theorem mean16_273 : core data16 dataPacked16 273 = true :=
  numericU273 Numeric.ok_16_273_a4 Numeric.ok_16_273_a3 Numeric.ok_16_273_b4 Numeric.ok_16_273_b3
private theorem mean16_274 : core data16 dataPacked16 274 = true :=
  numericU274 Numeric.ok_16_274_a4 Numeric.ok_16_274_a3 Numeric.ok_16_274_b4 Numeric.ok_16_274_b3
private theorem mean16_275 : core data16 dataPacked16 275 = true :=
  numericU275 Numeric.ok_16_275_a4 Numeric.ok_16_275_a3 Numeric.ok_16_275_b4 Numeric.ok_16_275_b3
private theorem mean16_276 : core data16 dataPacked16 276 = true :=
  numericU276 Numeric.ok_16_276_a4 Numeric.ok_16_276_a3 Numeric.ok_16_276_b4 Numeric.ok_16_276_b3
private theorem mean16_277 : core data16 dataPacked16 277 = true :=
  numericU277 Numeric.ok_16_277_a4 Numeric.ok_16_277_a3 Numeric.ok_16_277_b4 Numeric.ok_16_277_b3
private theorem mean16_278 : core data16 dataPacked16 278 = true :=
  numericU278 Numeric.ok_16_278_a4 Numeric.ok_16_278_a3 Numeric.ok_16_278_b4 Numeric.ok_16_278_b3
private theorem mean16_279 : core data16 dataPacked16 279 = true :=
  numericU279 Numeric.ok_16_279_a4 Numeric.ok_16_279_a3 Numeric.ok_16_279_b4 Numeric.ok_16_279_b3

theorem spanE16V272 : Segment data16 dataPacked16 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean16_272)
  (single mean16_273))
  (join 274 1 1
  (single mean16_274)
  (single mean16_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean16_276)
  (single mean16_277))
  (join 278 1 1
  (single mean16_278)
  (single mean16_279))))

private theorem mean16_280 : core data16 dataPacked16 280 = true :=
  numericU280 Numeric.ok_16_280_a4 Numeric.ok_16_280_a3 Numeric.ok_16_280_b4 Numeric.ok_16_280_b3
private theorem mean16_281 : core data16 dataPacked16 281 = true :=
  numericU281 Numeric.ok_16_281_a4 Numeric.ok_16_281_a3 Numeric.ok_16_281_b4 Numeric.ok_16_281_b3
private theorem mean16_282 : core data16 dataPacked16 282 = true :=
  numericU282 Numeric.ok_16_282_a4 Numeric.ok_16_282_a3 Numeric.ok_16_282_b4 Numeric.ok_16_282_b3
private theorem mean16_283 : core data16 dataPacked16 283 = true :=
  numericU283 Numeric.ok_16_283_a4 Numeric.ok_16_283_a3 Numeric.ok_16_283_b4 Numeric.ok_16_283_b3
private theorem mean16_284 : core data16 dataPacked16 284 = true :=
  numericU284 Numeric.ok_16_284_a4 Numeric.ok_16_284_a3 Numeric.ok_16_284_b4 Numeric.ok_16_284_b3
private theorem mean16_285 : core data16 dataPacked16 285 = true :=
  numericU285 Numeric.ok_16_285_a4 Numeric.ok_16_285_a3 Numeric.ok_16_285_b4 Numeric.ok_16_285_b3
private theorem mean16_286 : core data16 dataPacked16 286 = true :=
  numericU286 Numeric.ok_16_286_a4 Numeric.ok_16_286_a3 Numeric.ok_16_286_b4 Numeric.ok_16_286_b3
private theorem mean16_287 : core data16 dataPacked16 287 = true :=
  numericU287 Numeric.ok_16_287_a4 Numeric.ok_16_287_a3 Numeric.ok_16_287_b4 Numeric.ok_16_287_b3

theorem spanE16V280 : Segment data16 dataPacked16 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean16_280)
  (single mean16_281))
  (join 282 1 1
  (single mean16_282)
  (single mean16_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean16_284)
  (single mean16_285))
  (join 286 1 1
  (single mean16_286)
  (single mean16_287))))

private theorem mean16_288 : core data16 dataPacked16 288 = true :=
  numericU288 Numeric.ok_16_288_a4 Numeric.ok_16_288_a3 Numeric.ok_16_288_b4 Numeric.ok_16_288_b3
private theorem mean16_289 : core data16 dataPacked16 289 = true :=
  numericU289 Numeric.ok_16_289_a4 Numeric.ok_16_289_a3 Numeric.ok_16_289_b4 Numeric.ok_16_289_b3
private theorem mean16_290 : core data16 dataPacked16 290 = true :=
  numericU290 Numeric.ok_16_290_a4 Numeric.ok_16_290_a3 Numeric.ok_16_290_b4 Numeric.ok_16_290_b3
private theorem mean16_291 : core data16 dataPacked16 291 = true :=
  numericU291 Numeric.ok_16_291_a4 Numeric.ok_16_291_a3 Numeric.ok_16_291_b4 Numeric.ok_16_291_b3
private theorem mean16_292 : core data16 dataPacked16 292 = true :=
  numericU292 Numeric.ok_16_292_a4 Numeric.ok_16_292_a3 Numeric.ok_16_292_b4 Numeric.ok_16_292_b3
private theorem mean16_293 : core data16 dataPacked16 293 = true :=
  numericU293 Numeric.ok_16_293_a4 Numeric.ok_16_293_a3 Numeric.ok_16_293_b4 Numeric.ok_16_293_b3
private theorem mean16_294 : core data16 dataPacked16 294 = true :=
  numericU294 Numeric.ok_16_294_a4 Numeric.ok_16_294_a3 Numeric.ok_16_294_b4 Numeric.ok_16_294_b3
private theorem mean16_295 : core data16 dataPacked16 295 = true :=
  numericU295 Numeric.ok_16_295_a4 Numeric.ok_16_295_a3 Numeric.ok_16_295_b4 Numeric.ok_16_295_b3

theorem spanE16V288 : Segment data16 dataPacked16 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean16_288)
  (single mean16_289))
  (join 290 1 1
  (single mean16_290)
  (single mean16_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean16_292)
  (single mean16_293))
  (join 294 1 1
  (single mean16_294)
  (single mean16_295))))

private theorem mean16_296 : core data16 dataPacked16 296 = true :=
  numericU296 Numeric.ok_16_296_a4 Numeric.ok_16_296_a3 Numeric.ok_16_296_b4 Numeric.ok_16_296_b3
private theorem mean16_297 : core data16 dataPacked16 297 = true :=
  numericU297 Numeric.ok_16_297_a4 Numeric.ok_16_297_a3 Numeric.ok_16_297_b4 Numeric.ok_16_297_b3
private theorem mean16_298 : core data16 dataPacked16 298 = true :=
  numericU298 Numeric.ok_16_298_a4 Numeric.ok_16_298_a3 Numeric.ok_16_298_b4 Numeric.ok_16_298_b3
private theorem mean16_299 : core data16 dataPacked16 299 = true :=
  numericU299 Numeric.ok_16_299_a4 Numeric.ok_16_299_a3 Numeric.ok_16_299_b4 Numeric.ok_16_299_b3
private theorem mean16_300 : core data16 dataPacked16 300 = true :=
  numericU300 Numeric.ok_16_300_a4 Numeric.ok_16_300_b4

theorem spanE16V296 : Segment data16 dataPacked16 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean16_296)
  (single mean16_297))
  (join 298 1 2
  (single mean16_298)
  (join 299 1 1
  (single mean16_299)
  (single mean16_300))))


end Reservations.Exterior.CertKernel.Ultra
