import Reservations.UltraData15
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E15V176
import Reservations.Numeric.E15V184
import Reservations.Numeric.E15V192
import Reservations.Numeric.E15V200
import Reservations.Numeric.E15V208
import Reservations.Numeric.E15V216
import Reservations.Numeric.E15V224
import Reservations.Numeric.E15V232
import Reservations.Numeric.E15V240
import Reservations.Numeric.E15V248
import Reservations.Numeric.E15V256
import Reservations.Numeric.E15V264
import Reservations.Numeric.E15V272
import Reservations.Numeric.E15V280
import Reservations.Numeric.E15V288

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean15_176 : core data15 dataPacked15 176 = true :=
  numericU176 Numeric.ok_15_176_a4 Numeric.ok_15_176_a3 Numeric.ok_15_176_a2 Numeric.ok_15_176_b4 Numeric.ok_15_176_b3 Numeric.ok_15_176_b2
private theorem mean15_177 : core data15 dataPacked15 177 = true :=
  numericU177 Numeric.ok_15_177_a4 Numeric.ok_15_177_a3 Numeric.ok_15_177_a2 Numeric.ok_15_177_b4 Numeric.ok_15_177_b3 Numeric.ok_15_177_b2
private theorem mean15_178 : core data15 dataPacked15 178 = true :=
  numericU178 Numeric.ok_15_178_a4 Numeric.ok_15_178_a3 Numeric.ok_15_178_a2 Numeric.ok_15_178_b4 Numeric.ok_15_178_b3 Numeric.ok_15_178_b2
private theorem mean15_179 : core data15 dataPacked15 179 = true :=
  numericU179 Numeric.ok_15_179_a4 Numeric.ok_15_179_a3 Numeric.ok_15_179_a2 Numeric.ok_15_179_b4 Numeric.ok_15_179_b3 Numeric.ok_15_179_b2
private theorem mean15_180 : core data15 dataPacked15 180 = true :=
  numericU180 Numeric.ok_15_180_a4 Numeric.ok_15_180_a3 Numeric.ok_15_180_a2 Numeric.ok_15_180_b4 Numeric.ok_15_180_b3 Numeric.ok_15_180_b2
private theorem mean15_181 : core data15 dataPacked15 181 = true :=
  numericU181 Numeric.ok_15_181_a4 Numeric.ok_15_181_a3 Numeric.ok_15_181_a2 Numeric.ok_15_181_b4 Numeric.ok_15_181_b3 Numeric.ok_15_181_b2
private theorem mean15_182 : core data15 dataPacked15 182 = true :=
  numericU182 Numeric.ok_15_182_a4 Numeric.ok_15_182_a3 Numeric.ok_15_182_a2 Numeric.ok_15_182_b4 Numeric.ok_15_182_b3 Numeric.ok_15_182_b2
private theorem mean15_183 : core data15 dataPacked15 183 = true :=
  numericU183 Numeric.ok_15_183_a4 Numeric.ok_15_183_a3 Numeric.ok_15_183_a2 Numeric.ok_15_183_b4 Numeric.ok_15_183_b3 Numeric.ok_15_183_b2

theorem spanE15V176 : Segment data15 dataPacked15 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean15_176)
  (single mean15_177))
  (join 178 1 1
  (single mean15_178)
  (single mean15_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean15_180)
  (single mean15_181))
  (join 182 1 1
  (single mean15_182)
  (single mean15_183))))

private theorem mean15_184 : core data15 dataPacked15 184 = true :=
  numericU184 Numeric.ok_15_184_a4 Numeric.ok_15_184_a3 Numeric.ok_15_184_a2 Numeric.ok_15_184_b4 Numeric.ok_15_184_b3 Numeric.ok_15_184_b2
private theorem mean15_185 : core data15 dataPacked15 185 = true :=
  numericU185 Numeric.ok_15_185_a4 Numeric.ok_15_185_a3 Numeric.ok_15_185_a2 Numeric.ok_15_185_b4 Numeric.ok_15_185_b3 Numeric.ok_15_185_b2
private theorem mean15_186 : core data15 dataPacked15 186 = true :=
  numericU186 Numeric.ok_15_186_a4 Numeric.ok_15_186_a3 Numeric.ok_15_186_a2 Numeric.ok_15_186_b4 Numeric.ok_15_186_b3 Numeric.ok_15_186_b2
private theorem mean15_187 : core data15 dataPacked15 187 = true :=
  numericU187 Numeric.ok_15_187_a4 Numeric.ok_15_187_a3 Numeric.ok_15_187_a2 Numeric.ok_15_187_b4 Numeric.ok_15_187_b3 Numeric.ok_15_187_b2
private theorem mean15_188 : core data15 dataPacked15 188 = true :=
  numericU188 Numeric.ok_15_188_a4 Numeric.ok_15_188_a3 Numeric.ok_15_188_a2 Numeric.ok_15_188_b4 Numeric.ok_15_188_b3 Numeric.ok_15_188_b2
private theorem mean15_189 : core data15 dataPacked15 189 = true :=
  numericU189 Numeric.ok_15_189_a4 Numeric.ok_15_189_a3 Numeric.ok_15_189_a2 Numeric.ok_15_189_b4 Numeric.ok_15_189_b3 Numeric.ok_15_189_b2
private theorem mean15_190 : core data15 dataPacked15 190 = true :=
  numericU190 Numeric.ok_15_190_a4 Numeric.ok_15_190_a3 Numeric.ok_15_190_a2 Numeric.ok_15_190_b4 Numeric.ok_15_190_b3 Numeric.ok_15_190_b2
private theorem mean15_191 : core data15 dataPacked15 191 = true :=
  numericU191 Numeric.ok_15_191_a4 Numeric.ok_15_191_a3 Numeric.ok_15_191_a2 Numeric.ok_15_191_b4 Numeric.ok_15_191_b3 Numeric.ok_15_191_b2

theorem spanE15V184 : Segment data15 dataPacked15 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean15_184)
  (single mean15_185))
  (join 186 1 1
  (single mean15_186)
  (single mean15_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean15_188)
  (single mean15_189))
  (join 190 1 1
  (single mean15_190)
  (single mean15_191))))

private theorem mean15_192 : core data15 dataPacked15 192 = true :=
  numericU192 Numeric.ok_15_192_a4 Numeric.ok_15_192_a3 Numeric.ok_15_192_a2 Numeric.ok_15_192_b4 Numeric.ok_15_192_b3 Numeric.ok_15_192_b2
private theorem mean15_193 : core data15 dataPacked15 193 = true :=
  numericU193 Numeric.ok_15_193_a4 Numeric.ok_15_193_a3 Numeric.ok_15_193_a2 Numeric.ok_15_193_b4 Numeric.ok_15_193_b3 Numeric.ok_15_193_b2
private theorem mean15_194 : core data15 dataPacked15 194 = true :=
  numericU194 Numeric.ok_15_194_a4 Numeric.ok_15_194_a3 Numeric.ok_15_194_a2 Numeric.ok_15_194_b4 Numeric.ok_15_194_b3 Numeric.ok_15_194_b2
private theorem mean15_195 : core data15 dataPacked15 195 = true :=
  numericU195 Numeric.ok_15_195_a4 Numeric.ok_15_195_a3 Numeric.ok_15_195_a2 Numeric.ok_15_195_b4 Numeric.ok_15_195_b3 Numeric.ok_15_195_b2
private theorem mean15_196 : core data15 dataPacked15 196 = true :=
  numericU196 Numeric.ok_15_196_a4 Numeric.ok_15_196_a3 Numeric.ok_15_196_a2 Numeric.ok_15_196_b4 Numeric.ok_15_196_b3 Numeric.ok_15_196_b2
private theorem mean15_197 : core data15 dataPacked15 197 = true :=
  numericU197 Numeric.ok_15_197_a4 Numeric.ok_15_197_a3 Numeric.ok_15_197_a2 Numeric.ok_15_197_b4 Numeric.ok_15_197_b3 Numeric.ok_15_197_b2
private theorem mean15_198 : core data15 dataPacked15 198 = true :=
  numericU198 Numeric.ok_15_198_a4 Numeric.ok_15_198_a3 Numeric.ok_15_198_a2 Numeric.ok_15_198_b4 Numeric.ok_15_198_b3 Numeric.ok_15_198_b2
private theorem mean15_199 : core data15 dataPacked15 199 = true :=
  numericU199 Numeric.ok_15_199_a4 Numeric.ok_15_199_a3 Numeric.ok_15_199_a2 Numeric.ok_15_199_b4 Numeric.ok_15_199_b3 Numeric.ok_15_199_b2

theorem spanE15V192 : Segment data15 dataPacked15 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean15_192)
  (single mean15_193))
  (join 194 1 1
  (single mean15_194)
  (single mean15_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean15_196)
  (single mean15_197))
  (join 198 1 1
  (single mean15_198)
  (single mean15_199))))

private theorem mean15_200 : core data15 dataPacked15 200 = true :=
  numericU200 Numeric.ok_15_200_a4 Numeric.ok_15_200_a3 Numeric.ok_15_200_b4 Numeric.ok_15_200_b3
private theorem mean15_201 : core data15 dataPacked15 201 = true :=
  numericU201 Numeric.ok_15_201_a4 Numeric.ok_15_201_a3 Numeric.ok_15_201_b4 Numeric.ok_15_201_b3
private theorem mean15_202 : core data15 dataPacked15 202 = true :=
  numericU202 Numeric.ok_15_202_a4 Numeric.ok_15_202_a3 Numeric.ok_15_202_b4 Numeric.ok_15_202_b3
private theorem mean15_203 : core data15 dataPacked15 203 = true :=
  numericU203 Numeric.ok_15_203_a4 Numeric.ok_15_203_a3 Numeric.ok_15_203_b4 Numeric.ok_15_203_b3
private theorem mean15_204 : core data15 dataPacked15 204 = true :=
  numericU204 Numeric.ok_15_204_a4 Numeric.ok_15_204_a3 Numeric.ok_15_204_b4 Numeric.ok_15_204_b3
private theorem mean15_205 : core data15 dataPacked15 205 = true :=
  numericU205 Numeric.ok_15_205_a4 Numeric.ok_15_205_a3 Numeric.ok_15_205_b4 Numeric.ok_15_205_b3
private theorem mean15_206 : core data15 dataPacked15 206 = true :=
  numericU206 Numeric.ok_15_206_a4 Numeric.ok_15_206_a3 Numeric.ok_15_206_b4 Numeric.ok_15_206_b3
private theorem mean15_207 : core data15 dataPacked15 207 = true :=
  numericU207 Numeric.ok_15_207_a4 Numeric.ok_15_207_a3 Numeric.ok_15_207_b4 Numeric.ok_15_207_b3

theorem spanE15V200 : Segment data15 dataPacked15 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean15_200)
  (single mean15_201))
  (join 202 1 1
  (single mean15_202)
  (single mean15_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean15_204)
  (single mean15_205))
  (join 206 1 1
  (single mean15_206)
  (single mean15_207))))

private theorem mean15_208 : core data15 dataPacked15 208 = true :=
  numericU208 Numeric.ok_15_208_a4 Numeric.ok_15_208_a3 Numeric.ok_15_208_b4 Numeric.ok_15_208_b3
private theorem mean15_209 : core data15 dataPacked15 209 = true :=
  numericU209 Numeric.ok_15_209_a4 Numeric.ok_15_209_a3 Numeric.ok_15_209_b4 Numeric.ok_15_209_b3
private theorem mean15_210 : core data15 dataPacked15 210 = true :=
  numericU210 Numeric.ok_15_210_a4 Numeric.ok_15_210_a3 Numeric.ok_15_210_b4 Numeric.ok_15_210_b3
private theorem mean15_211 : core data15 dataPacked15 211 = true :=
  numericU211 Numeric.ok_15_211_a4 Numeric.ok_15_211_a3 Numeric.ok_15_211_b4 Numeric.ok_15_211_b3
private theorem mean15_212 : core data15 dataPacked15 212 = true :=
  numericU212 Numeric.ok_15_212_a4 Numeric.ok_15_212_a3 Numeric.ok_15_212_b4 Numeric.ok_15_212_b3
private theorem mean15_213 : core data15 dataPacked15 213 = true :=
  numericU213 Numeric.ok_15_213_a4 Numeric.ok_15_213_a3 Numeric.ok_15_213_b4 Numeric.ok_15_213_b3
private theorem mean15_214 : core data15 dataPacked15 214 = true :=
  numericU214 Numeric.ok_15_214_a4 Numeric.ok_15_214_a3 Numeric.ok_15_214_b4 Numeric.ok_15_214_b3
private theorem mean15_215 : core data15 dataPacked15 215 = true :=
  numericU215 Numeric.ok_15_215_a4 Numeric.ok_15_215_a3 Numeric.ok_15_215_b4 Numeric.ok_15_215_b3

theorem spanE15V208 : Segment data15 dataPacked15 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean15_208)
  (single mean15_209))
  (join 210 1 1
  (single mean15_210)
  (single mean15_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean15_212)
  (single mean15_213))
  (join 214 1 1
  (single mean15_214)
  (single mean15_215))))

private theorem mean15_216 : core data15 dataPacked15 216 = true :=
  numericU216 Numeric.ok_15_216_a4 Numeric.ok_15_216_a3 Numeric.ok_15_216_b4 Numeric.ok_15_216_b3
private theorem mean15_217 : core data15 dataPacked15 217 = true :=
  numericU217 Numeric.ok_15_217_a4 Numeric.ok_15_217_a3 Numeric.ok_15_217_b4 Numeric.ok_15_217_b3
private theorem mean15_218 : core data15 dataPacked15 218 = true :=
  numericU218 Numeric.ok_15_218_a4 Numeric.ok_15_218_a3 Numeric.ok_15_218_b4 Numeric.ok_15_218_b3
private theorem mean15_219 : core data15 dataPacked15 219 = true :=
  numericU219 Numeric.ok_15_219_a4 Numeric.ok_15_219_a3 Numeric.ok_15_219_b4 Numeric.ok_15_219_b3
private theorem mean15_220 : core data15 dataPacked15 220 = true :=
  numericU220 Numeric.ok_15_220_a4 Numeric.ok_15_220_a3 Numeric.ok_15_220_b4 Numeric.ok_15_220_b3
private theorem mean15_221 : core data15 dataPacked15 221 = true :=
  numericU221 Numeric.ok_15_221_a4 Numeric.ok_15_221_a3 Numeric.ok_15_221_b4 Numeric.ok_15_221_b3
private theorem mean15_222 : core data15 dataPacked15 222 = true :=
  numericU222 Numeric.ok_15_222_a4 Numeric.ok_15_222_a3 Numeric.ok_15_222_b4 Numeric.ok_15_222_b3
private theorem mean15_223 : core data15 dataPacked15 223 = true :=
  numericU223 Numeric.ok_15_223_a4 Numeric.ok_15_223_a3 Numeric.ok_15_223_b4 Numeric.ok_15_223_b3

theorem spanE15V216 : Segment data15 dataPacked15 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean15_216)
  (single mean15_217))
  (join 218 1 1
  (single mean15_218)
  (single mean15_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean15_220)
  (single mean15_221))
  (join 222 1 1
  (single mean15_222)
  (single mean15_223))))

private theorem mean15_224 : core data15 dataPacked15 224 = true :=
  numericU224 Numeric.ok_15_224_a4 Numeric.ok_15_224_a3 Numeric.ok_15_224_b4 Numeric.ok_15_224_b3
private theorem mean15_225 : core data15 dataPacked15 225 = true :=
  numericU225 Numeric.ok_15_225_a4 Numeric.ok_15_225_a3 Numeric.ok_15_225_b4 Numeric.ok_15_225_b3
private theorem mean15_226 : core data15 dataPacked15 226 = true :=
  numericU226 Numeric.ok_15_226_a4 Numeric.ok_15_226_a3 Numeric.ok_15_226_b4 Numeric.ok_15_226_b3
private theorem mean15_227 : core data15 dataPacked15 227 = true :=
  numericU227 Numeric.ok_15_227_a4 Numeric.ok_15_227_a3 Numeric.ok_15_227_b4 Numeric.ok_15_227_b3
private theorem mean15_228 : core data15 dataPacked15 228 = true :=
  numericU228 Numeric.ok_15_228_a4 Numeric.ok_15_228_a3 Numeric.ok_15_228_b4 Numeric.ok_15_228_b3
private theorem mean15_229 : core data15 dataPacked15 229 = true :=
  numericU229 Numeric.ok_15_229_a4 Numeric.ok_15_229_a3 Numeric.ok_15_229_b4 Numeric.ok_15_229_b3
private theorem mean15_230 : core data15 dataPacked15 230 = true :=
  numericU230 Numeric.ok_15_230_a4 Numeric.ok_15_230_a3 Numeric.ok_15_230_b4 Numeric.ok_15_230_b3
private theorem mean15_231 : core data15 dataPacked15 231 = true :=
  numericU231 Numeric.ok_15_231_a4 Numeric.ok_15_231_a3 Numeric.ok_15_231_b4 Numeric.ok_15_231_b3

theorem spanE15V224 : Segment data15 dataPacked15 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean15_224)
  (single mean15_225))
  (join 226 1 1
  (single mean15_226)
  (single mean15_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean15_228)
  (single mean15_229))
  (join 230 1 1
  (single mean15_230)
  (single mean15_231))))

private theorem mean15_232 : core data15 dataPacked15 232 = true :=
  numericU232 Numeric.ok_15_232_a4 Numeric.ok_15_232_a3 Numeric.ok_15_232_b4 Numeric.ok_15_232_b3
private theorem mean15_233 : core data15 dataPacked15 233 = true :=
  numericU233 Numeric.ok_15_233_a4 Numeric.ok_15_233_a3 Numeric.ok_15_233_b4 Numeric.ok_15_233_b3
private theorem mean15_234 : core data15 dataPacked15 234 = true :=
  numericU234 Numeric.ok_15_234_a4 Numeric.ok_15_234_a3 Numeric.ok_15_234_b4 Numeric.ok_15_234_b3
private theorem mean15_235 : core data15 dataPacked15 235 = true :=
  numericU235 Numeric.ok_15_235_a4 Numeric.ok_15_235_a3 Numeric.ok_15_235_b4 Numeric.ok_15_235_b3
private theorem mean15_236 : core data15 dataPacked15 236 = true :=
  numericU236 Numeric.ok_15_236_a4 Numeric.ok_15_236_a3 Numeric.ok_15_236_b4 Numeric.ok_15_236_b3
private theorem mean15_237 : core data15 dataPacked15 237 = true :=
  numericU237 Numeric.ok_15_237_a4 Numeric.ok_15_237_a3 Numeric.ok_15_237_b4 Numeric.ok_15_237_b3
private theorem mean15_238 : core data15 dataPacked15 238 = true :=
  numericU238 Numeric.ok_15_238_a4 Numeric.ok_15_238_a3 Numeric.ok_15_238_b4 Numeric.ok_15_238_b3
private theorem mean15_239 : core data15 dataPacked15 239 = true :=
  numericU239 Numeric.ok_15_239_a4 Numeric.ok_15_239_a3 Numeric.ok_15_239_b4 Numeric.ok_15_239_b3

theorem spanE15V232 : Segment data15 dataPacked15 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean15_232)
  (single mean15_233))
  (join 234 1 1
  (single mean15_234)
  (single mean15_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean15_236)
  (single mean15_237))
  (join 238 1 1
  (single mean15_238)
  (single mean15_239))))

private theorem mean15_240 : core data15 dataPacked15 240 = true :=
  numericU240 Numeric.ok_15_240_a4 Numeric.ok_15_240_a3 Numeric.ok_15_240_b4 Numeric.ok_15_240_b3
private theorem mean15_241 : core data15 dataPacked15 241 = true :=
  numericU241 Numeric.ok_15_241_a4 Numeric.ok_15_241_a3 Numeric.ok_15_241_b4 Numeric.ok_15_241_b3
private theorem mean15_242 : core data15 dataPacked15 242 = true :=
  numericU242 Numeric.ok_15_242_a4 Numeric.ok_15_242_a3 Numeric.ok_15_242_b4 Numeric.ok_15_242_b3
private theorem mean15_243 : core data15 dataPacked15 243 = true :=
  numericU243 Numeric.ok_15_243_a4 Numeric.ok_15_243_a3 Numeric.ok_15_243_b4 Numeric.ok_15_243_b3
private theorem mean15_244 : core data15 dataPacked15 244 = true :=
  numericU244 Numeric.ok_15_244_a4 Numeric.ok_15_244_a3 Numeric.ok_15_244_b4 Numeric.ok_15_244_b3
private theorem mean15_245 : core data15 dataPacked15 245 = true :=
  numericU245 Numeric.ok_15_245_a4 Numeric.ok_15_245_a3 Numeric.ok_15_245_b4 Numeric.ok_15_245_b3
private theorem mean15_246 : core data15 dataPacked15 246 = true :=
  numericU246 Numeric.ok_15_246_a4 Numeric.ok_15_246_a3 Numeric.ok_15_246_b4 Numeric.ok_15_246_b3
private theorem mean15_247 : core data15 dataPacked15 247 = true :=
  numericU247 Numeric.ok_15_247_a4 Numeric.ok_15_247_a3 Numeric.ok_15_247_b4 Numeric.ok_15_247_b3

theorem spanE15V240 : Segment data15 dataPacked15 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean15_240)
  (single mean15_241))
  (join 242 1 1
  (single mean15_242)
  (single mean15_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean15_244)
  (single mean15_245))
  (join 246 1 1
  (single mean15_246)
  (single mean15_247))))

private theorem mean15_248 : core data15 dataPacked15 248 = true :=
  numericU248 Numeric.ok_15_248_a4 Numeric.ok_15_248_a3 Numeric.ok_15_248_b4 Numeric.ok_15_248_b3
private theorem mean15_249 : core data15 dataPacked15 249 = true :=
  numericU249 Numeric.ok_15_249_a4 Numeric.ok_15_249_a3 Numeric.ok_15_249_b4 Numeric.ok_15_249_b3
private theorem mean15_250 : core data15 dataPacked15 250 = true :=
  numericU250 Numeric.ok_15_250_a4 Numeric.ok_15_250_a3 Numeric.ok_15_250_b4 Numeric.ok_15_250_b3
private theorem mean15_251 : core data15 dataPacked15 251 = true :=
  numericU251 Numeric.ok_15_251_a4 Numeric.ok_15_251_a3 Numeric.ok_15_251_b4 Numeric.ok_15_251_b3
private theorem mean15_252 : core data15 dataPacked15 252 = true :=
  numericU252 Numeric.ok_15_252_a4 Numeric.ok_15_252_a3 Numeric.ok_15_252_b4 Numeric.ok_15_252_b3
private theorem mean15_253 : core data15 dataPacked15 253 = true :=
  numericU253 Numeric.ok_15_253_a4 Numeric.ok_15_253_a3 Numeric.ok_15_253_b4 Numeric.ok_15_253_b3
private theorem mean15_254 : core data15 dataPacked15 254 = true :=
  numericU254 Numeric.ok_15_254_a4 Numeric.ok_15_254_a3 Numeric.ok_15_254_b4 Numeric.ok_15_254_b3
private theorem mean15_255 : core data15 dataPacked15 255 = true :=
  numericU255 Numeric.ok_15_255_a4 Numeric.ok_15_255_a3 Numeric.ok_15_255_b4 Numeric.ok_15_255_b3

theorem spanE15V248 : Segment data15 dataPacked15 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean15_248)
  (single mean15_249))
  (join 250 1 1
  (single mean15_250)
  (single mean15_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean15_252)
  (single mean15_253))
  (join 254 1 1
  (single mean15_254)
  (single mean15_255))))

private theorem mean15_256 : core data15 dataPacked15 256 = true :=
  numericU256 Numeric.ok_15_256_a4 Numeric.ok_15_256_a3 Numeric.ok_15_256_b4 Numeric.ok_15_256_b3
private theorem mean15_257 : core data15 dataPacked15 257 = true :=
  numericU257 Numeric.ok_15_257_a4 Numeric.ok_15_257_a3 Numeric.ok_15_257_b4 Numeric.ok_15_257_b3
private theorem mean15_258 : core data15 dataPacked15 258 = true :=
  numericU258 Numeric.ok_15_258_a4 Numeric.ok_15_258_a3 Numeric.ok_15_258_b4 Numeric.ok_15_258_b3
private theorem mean15_259 : core data15 dataPacked15 259 = true :=
  numericU259 Numeric.ok_15_259_a4 Numeric.ok_15_259_a3 Numeric.ok_15_259_b4 Numeric.ok_15_259_b3
private theorem mean15_260 : core data15 dataPacked15 260 = true :=
  numericU260 Numeric.ok_15_260_a4 Numeric.ok_15_260_a3 Numeric.ok_15_260_b4 Numeric.ok_15_260_b3
private theorem mean15_261 : core data15 dataPacked15 261 = true :=
  numericU261 Numeric.ok_15_261_a4 Numeric.ok_15_261_a3 Numeric.ok_15_261_b4 Numeric.ok_15_261_b3
private theorem mean15_262 : core data15 dataPacked15 262 = true :=
  numericU262 Numeric.ok_15_262_a4 Numeric.ok_15_262_a3 Numeric.ok_15_262_b4 Numeric.ok_15_262_b3
private theorem mean15_263 : core data15 dataPacked15 263 = true :=
  numericU263 Numeric.ok_15_263_a4 Numeric.ok_15_263_a3 Numeric.ok_15_263_b4 Numeric.ok_15_263_b3

theorem spanE15V256 : Segment data15 dataPacked15 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean15_256)
  (single mean15_257))
  (join 258 1 1
  (single mean15_258)
  (single mean15_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean15_260)
  (single mean15_261))
  (join 262 1 1
  (single mean15_262)
  (single mean15_263))))

private theorem mean15_264 : core data15 dataPacked15 264 = true :=
  numericU264 Numeric.ok_15_264_a4 Numeric.ok_15_264_a3 Numeric.ok_15_264_b4 Numeric.ok_15_264_b3
private theorem mean15_265 : core data15 dataPacked15 265 = true :=
  numericU265 Numeric.ok_15_265_a4 Numeric.ok_15_265_a3 Numeric.ok_15_265_b4 Numeric.ok_15_265_b3
private theorem mean15_266 : core data15 dataPacked15 266 = true :=
  numericU266 Numeric.ok_15_266_a4 Numeric.ok_15_266_a3 Numeric.ok_15_266_b4 Numeric.ok_15_266_b3
private theorem mean15_267 : core data15 dataPacked15 267 = true :=
  numericU267 Numeric.ok_15_267_a4 Numeric.ok_15_267_a3 Numeric.ok_15_267_b4 Numeric.ok_15_267_b3
private theorem mean15_268 : core data15 dataPacked15 268 = true :=
  numericU268 Numeric.ok_15_268_a4 Numeric.ok_15_268_a3 Numeric.ok_15_268_b4 Numeric.ok_15_268_b3
private theorem mean15_269 : core data15 dataPacked15 269 = true :=
  numericU269 Numeric.ok_15_269_a4 Numeric.ok_15_269_a3 Numeric.ok_15_269_b4 Numeric.ok_15_269_b3
private theorem mean15_270 : core data15 dataPacked15 270 = true :=
  numericU270 Numeric.ok_15_270_a4 Numeric.ok_15_270_a3 Numeric.ok_15_270_b4 Numeric.ok_15_270_b3
private theorem mean15_271 : core data15 dataPacked15 271 = true :=
  numericU271 Numeric.ok_15_271_a4 Numeric.ok_15_271_a3 Numeric.ok_15_271_b4 Numeric.ok_15_271_b3

theorem spanE15V264 : Segment data15 dataPacked15 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean15_264)
  (single mean15_265))
  (join 266 1 1
  (single mean15_266)
  (single mean15_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean15_268)
  (single mean15_269))
  (join 270 1 1
  (single mean15_270)
  (single mean15_271))))

private theorem mean15_272 : core data15 dataPacked15 272 = true :=
  numericU272 Numeric.ok_15_272_a4 Numeric.ok_15_272_a3 Numeric.ok_15_272_b4 Numeric.ok_15_272_b3
private theorem mean15_273 : core data15 dataPacked15 273 = true :=
  numericU273 Numeric.ok_15_273_a4 Numeric.ok_15_273_a3 Numeric.ok_15_273_b4 Numeric.ok_15_273_b3
private theorem mean15_274 : core data15 dataPacked15 274 = true :=
  numericU274 Numeric.ok_15_274_a4 Numeric.ok_15_274_a3 Numeric.ok_15_274_b4 Numeric.ok_15_274_b3
private theorem mean15_275 : core data15 dataPacked15 275 = true :=
  numericU275 Numeric.ok_15_275_a4 Numeric.ok_15_275_a3 Numeric.ok_15_275_b4 Numeric.ok_15_275_b3
private theorem mean15_276 : core data15 dataPacked15 276 = true :=
  numericU276 Numeric.ok_15_276_a4 Numeric.ok_15_276_a3 Numeric.ok_15_276_b4 Numeric.ok_15_276_b3
private theorem mean15_277 : core data15 dataPacked15 277 = true :=
  numericU277 Numeric.ok_15_277_a4 Numeric.ok_15_277_a3 Numeric.ok_15_277_b4 Numeric.ok_15_277_b3
private theorem mean15_278 : core data15 dataPacked15 278 = true :=
  numericU278 Numeric.ok_15_278_a4 Numeric.ok_15_278_a3 Numeric.ok_15_278_b4 Numeric.ok_15_278_b3
private theorem mean15_279 : core data15 dataPacked15 279 = true :=
  numericU279 Numeric.ok_15_279_a4 Numeric.ok_15_279_a3 Numeric.ok_15_279_b4 Numeric.ok_15_279_b3

theorem spanE15V272 : Segment data15 dataPacked15 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean15_272)
  (single mean15_273))
  (join 274 1 1
  (single mean15_274)
  (single mean15_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean15_276)
  (single mean15_277))
  (join 278 1 1
  (single mean15_278)
  (single mean15_279))))

private theorem mean15_280 : core data15 dataPacked15 280 = true :=
  numericU280 Numeric.ok_15_280_a4 Numeric.ok_15_280_a3 Numeric.ok_15_280_b4 Numeric.ok_15_280_b3
private theorem mean15_281 : core data15 dataPacked15 281 = true :=
  numericU281 Numeric.ok_15_281_a4 Numeric.ok_15_281_a3 Numeric.ok_15_281_b4 Numeric.ok_15_281_b3
private theorem mean15_282 : core data15 dataPacked15 282 = true :=
  numericU282 Numeric.ok_15_282_a4 Numeric.ok_15_282_a3 Numeric.ok_15_282_b4 Numeric.ok_15_282_b3
private theorem mean15_283 : core data15 dataPacked15 283 = true :=
  numericU283 Numeric.ok_15_283_a4 Numeric.ok_15_283_a3 Numeric.ok_15_283_b4 Numeric.ok_15_283_b3
private theorem mean15_284 : core data15 dataPacked15 284 = true :=
  numericU284 Numeric.ok_15_284_a4 Numeric.ok_15_284_a3 Numeric.ok_15_284_b4 Numeric.ok_15_284_b3
private theorem mean15_285 : core data15 dataPacked15 285 = true :=
  numericU285 Numeric.ok_15_285_a4 Numeric.ok_15_285_a3 Numeric.ok_15_285_b4 Numeric.ok_15_285_b3
private theorem mean15_286 : core data15 dataPacked15 286 = true :=
  numericU286 Numeric.ok_15_286_a4 Numeric.ok_15_286_a3 Numeric.ok_15_286_b4 Numeric.ok_15_286_b3
private theorem mean15_287 : core data15 dataPacked15 287 = true :=
  numericU287 Numeric.ok_15_287_a4 Numeric.ok_15_287_a3 Numeric.ok_15_287_b4 Numeric.ok_15_287_b3

theorem spanE15V280 : Segment data15 dataPacked15 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean15_280)
  (single mean15_281))
  (join 282 1 1
  (single mean15_282)
  (single mean15_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean15_284)
  (single mean15_285))
  (join 286 1 1
  (single mean15_286)
  (single mean15_287))))

private theorem mean15_288 : core data15 dataPacked15 288 = true :=
  numericU288 Numeric.ok_15_288_a4 Numeric.ok_15_288_a3 Numeric.ok_15_288_b4 Numeric.ok_15_288_b3
private theorem mean15_289 : core data15 dataPacked15 289 = true :=
  numericU289 Numeric.ok_15_289_a4 Numeric.ok_15_289_a3 Numeric.ok_15_289_b4 Numeric.ok_15_289_b3
private theorem mean15_290 : core data15 dataPacked15 290 = true :=
  numericU290 Numeric.ok_15_290_a4 Numeric.ok_15_290_a3 Numeric.ok_15_290_b4 Numeric.ok_15_290_b3
private theorem mean15_291 : core data15 dataPacked15 291 = true :=
  numericU291 Numeric.ok_15_291_a4 Numeric.ok_15_291_a3 Numeric.ok_15_291_b4 Numeric.ok_15_291_b3
private theorem mean15_292 : core data15 dataPacked15 292 = true :=
  numericU292 Numeric.ok_15_292_a4 Numeric.ok_15_292_a3 Numeric.ok_15_292_b4 Numeric.ok_15_292_b3
private theorem mean15_293 : core data15 dataPacked15 293 = true :=
  numericU293 Numeric.ok_15_293_a4 Numeric.ok_15_293_a3 Numeric.ok_15_293_b4 Numeric.ok_15_293_b3
private theorem mean15_294 : core data15 dataPacked15 294 = true :=
  numericU294 Numeric.ok_15_294_a4 Numeric.ok_15_294_a3 Numeric.ok_15_294_b4 Numeric.ok_15_294_b3
private theorem mean15_295 : core data15 dataPacked15 295 = true :=
  numericU295 Numeric.ok_15_295_a4 Numeric.ok_15_295_a3 Numeric.ok_15_295_b4 Numeric.ok_15_295_b3

theorem spanE15V288 : Segment data15 dataPacked15 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean15_288)
  (single mean15_289))
  (join 290 1 1
  (single mean15_290)
  (single mean15_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean15_292)
  (single mean15_293))
  (join 294 1 1
  (single mean15_294)
  (single mean15_295))))


end Reservations.Exterior.CertKernel.Ultra
