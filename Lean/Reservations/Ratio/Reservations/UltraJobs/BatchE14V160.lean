import Reservations.UltraData14
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E14V160
import Reservations.Numeric.E14V168
import Reservations.Numeric.E14V176
import Reservations.Numeric.E14V184
import Reservations.Numeric.E14V192
import Reservations.Numeric.E14V200
import Reservations.Numeric.E14V208
import Reservations.Numeric.E14V216
import Reservations.Numeric.E14V224
import Reservations.Numeric.E14V232
import Reservations.Numeric.E14V240
import Reservations.Numeric.E14V248
import Reservations.Numeric.E14V256
import Reservations.Numeric.E14V264
import Reservations.Numeric.E14V272

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean14_160 : core data14 dataPacked14 160 = true :=
  numericU160 Numeric.ok_14_160_a4 Numeric.ok_14_160_a3 Numeric.ok_14_160_a2 Numeric.ok_14_160_b4 Numeric.ok_14_160_b3 Numeric.ok_14_160_b2
private theorem mean14_161 : core data14 dataPacked14 161 = true :=
  numericU161 Numeric.ok_14_161_a4 Numeric.ok_14_161_a3 Numeric.ok_14_161_a2 Numeric.ok_14_161_b4 Numeric.ok_14_161_b3 Numeric.ok_14_161_b2
private theorem mean14_162 : core data14 dataPacked14 162 = true :=
  numericU162 Numeric.ok_14_162_a4 Numeric.ok_14_162_a3 Numeric.ok_14_162_a2 Numeric.ok_14_162_b4 Numeric.ok_14_162_b3 Numeric.ok_14_162_b2
private theorem mean14_163 : core data14 dataPacked14 163 = true :=
  numericU163 Numeric.ok_14_163_a4 Numeric.ok_14_163_a3 Numeric.ok_14_163_a2 Numeric.ok_14_163_b4 Numeric.ok_14_163_b3 Numeric.ok_14_163_b2
private theorem mean14_164 : core data14 dataPacked14 164 = true :=
  numericU164 Numeric.ok_14_164_a4 Numeric.ok_14_164_a3 Numeric.ok_14_164_a2 Numeric.ok_14_164_b4 Numeric.ok_14_164_b3 Numeric.ok_14_164_b2
private theorem mean14_165 : core data14 dataPacked14 165 = true :=
  numericU165 Numeric.ok_14_165_a4 Numeric.ok_14_165_a3 Numeric.ok_14_165_a2 Numeric.ok_14_165_b4 Numeric.ok_14_165_b3 Numeric.ok_14_165_b2
private theorem mean14_166 : core data14 dataPacked14 166 = true :=
  numericU166 Numeric.ok_14_166_a4 Numeric.ok_14_166_a3 Numeric.ok_14_166_a2 Numeric.ok_14_166_b4 Numeric.ok_14_166_b3 Numeric.ok_14_166_b2
private theorem mean14_167 : core data14 dataPacked14 167 = true :=
  numericU167 Numeric.ok_14_167_a4 Numeric.ok_14_167_a3 Numeric.ok_14_167_a2 Numeric.ok_14_167_b4 Numeric.ok_14_167_b3 Numeric.ok_14_167_b2

theorem spanE14V160 : Segment data14 dataPacked14 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean14_160)
  (single mean14_161))
  (join 162 1 1
  (single mean14_162)
  (single mean14_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean14_164)
  (single mean14_165))
  (join 166 1 1
  (single mean14_166)
  (single mean14_167))))

private theorem mean14_168 : core data14 dataPacked14 168 = true :=
  numericU168 Numeric.ok_14_168_a4 Numeric.ok_14_168_a3 Numeric.ok_14_168_a2 Numeric.ok_14_168_b4 Numeric.ok_14_168_b3 Numeric.ok_14_168_b2
private theorem mean14_169 : core data14 dataPacked14 169 = true :=
  numericU169 Numeric.ok_14_169_a4 Numeric.ok_14_169_a3 Numeric.ok_14_169_a2 Numeric.ok_14_169_b4 Numeric.ok_14_169_b3 Numeric.ok_14_169_b2
private theorem mean14_170 : core data14 dataPacked14 170 = true :=
  numericU170 Numeric.ok_14_170_a4 Numeric.ok_14_170_a3 Numeric.ok_14_170_a2 Numeric.ok_14_170_b4 Numeric.ok_14_170_b3 Numeric.ok_14_170_b2
private theorem mean14_171 : core data14 dataPacked14 171 = true :=
  numericU171 Numeric.ok_14_171_a4 Numeric.ok_14_171_a3 Numeric.ok_14_171_a2 Numeric.ok_14_171_b4 Numeric.ok_14_171_b3 Numeric.ok_14_171_b2
private theorem mean14_172 : core data14 dataPacked14 172 = true :=
  numericU172 Numeric.ok_14_172_a4 Numeric.ok_14_172_a3 Numeric.ok_14_172_a2 Numeric.ok_14_172_b4 Numeric.ok_14_172_b3 Numeric.ok_14_172_b2
private theorem mean14_173 : core data14 dataPacked14 173 = true :=
  numericU173 Numeric.ok_14_173_a4 Numeric.ok_14_173_a3 Numeric.ok_14_173_a2 Numeric.ok_14_173_b4 Numeric.ok_14_173_b3 Numeric.ok_14_173_b2
private theorem mean14_174 : core data14 dataPacked14 174 = true :=
  numericU174 Numeric.ok_14_174_a4 Numeric.ok_14_174_a3 Numeric.ok_14_174_a2 Numeric.ok_14_174_b4 Numeric.ok_14_174_b3 Numeric.ok_14_174_b2
private theorem mean14_175 : core data14 dataPacked14 175 = true :=
  numericU175 Numeric.ok_14_175_a4 Numeric.ok_14_175_a3 Numeric.ok_14_175_a2 Numeric.ok_14_175_b4 Numeric.ok_14_175_b3 Numeric.ok_14_175_b2

theorem spanE14V168 : Segment data14 dataPacked14 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean14_168)
  (single mean14_169))
  (join 170 1 1
  (single mean14_170)
  (single mean14_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean14_172)
  (single mean14_173))
  (join 174 1 1
  (single mean14_174)
  (single mean14_175))))

private theorem mean14_176 : core data14 dataPacked14 176 = true :=
  numericU176 Numeric.ok_14_176_a4 Numeric.ok_14_176_a3 Numeric.ok_14_176_a2 Numeric.ok_14_176_b4 Numeric.ok_14_176_b3 Numeric.ok_14_176_b2
private theorem mean14_177 : core data14 dataPacked14 177 = true :=
  numericU177 Numeric.ok_14_177_a4 Numeric.ok_14_177_a3 Numeric.ok_14_177_a2 Numeric.ok_14_177_b4 Numeric.ok_14_177_b3 Numeric.ok_14_177_b2
private theorem mean14_178 : core data14 dataPacked14 178 = true :=
  numericU178 Numeric.ok_14_178_a4 Numeric.ok_14_178_a3 Numeric.ok_14_178_a2 Numeric.ok_14_178_b4 Numeric.ok_14_178_b3 Numeric.ok_14_178_b2
private theorem mean14_179 : core data14 dataPacked14 179 = true :=
  numericU179 Numeric.ok_14_179_a4 Numeric.ok_14_179_a3 Numeric.ok_14_179_a2 Numeric.ok_14_179_b4 Numeric.ok_14_179_b3 Numeric.ok_14_179_b2
private theorem mean14_180 : core data14 dataPacked14 180 = true :=
  numericU180 Numeric.ok_14_180_a4 Numeric.ok_14_180_a3 Numeric.ok_14_180_a2 Numeric.ok_14_180_b4 Numeric.ok_14_180_b3 Numeric.ok_14_180_b2
private theorem mean14_181 : core data14 dataPacked14 181 = true :=
  numericU181 Numeric.ok_14_181_a4 Numeric.ok_14_181_a3 Numeric.ok_14_181_a2 Numeric.ok_14_181_b4 Numeric.ok_14_181_b3 Numeric.ok_14_181_b2
private theorem mean14_182 : core data14 dataPacked14 182 = true :=
  numericU182 Numeric.ok_14_182_a4 Numeric.ok_14_182_a3 Numeric.ok_14_182_a2 Numeric.ok_14_182_b4 Numeric.ok_14_182_b3 Numeric.ok_14_182_b2
private theorem mean14_183 : core data14 dataPacked14 183 = true :=
  numericU183 Numeric.ok_14_183_a4 Numeric.ok_14_183_a3 Numeric.ok_14_183_a2 Numeric.ok_14_183_b4 Numeric.ok_14_183_b3 Numeric.ok_14_183_b2

theorem spanE14V176 : Segment data14 dataPacked14 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean14_176)
  (single mean14_177))
  (join 178 1 1
  (single mean14_178)
  (single mean14_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean14_180)
  (single mean14_181))
  (join 182 1 1
  (single mean14_182)
  (single mean14_183))))

private theorem mean14_184 : core data14 dataPacked14 184 = true :=
  numericU184 Numeric.ok_14_184_a4 Numeric.ok_14_184_a3 Numeric.ok_14_184_a2 Numeric.ok_14_184_b4 Numeric.ok_14_184_b3 Numeric.ok_14_184_b2
private theorem mean14_185 : core data14 dataPacked14 185 = true :=
  numericU185 Numeric.ok_14_185_a4 Numeric.ok_14_185_a3 Numeric.ok_14_185_a2 Numeric.ok_14_185_b4 Numeric.ok_14_185_b3 Numeric.ok_14_185_b2
private theorem mean14_186 : core data14 dataPacked14 186 = true :=
  numericU186 Numeric.ok_14_186_a4 Numeric.ok_14_186_a3 Numeric.ok_14_186_a2 Numeric.ok_14_186_b4 Numeric.ok_14_186_b3 Numeric.ok_14_186_b2
private theorem mean14_187 : core data14 dataPacked14 187 = true :=
  numericU187 Numeric.ok_14_187_a4 Numeric.ok_14_187_a3 Numeric.ok_14_187_a2 Numeric.ok_14_187_b4 Numeric.ok_14_187_b3 Numeric.ok_14_187_b2
private theorem mean14_188 : core data14 dataPacked14 188 = true :=
  numericU188 Numeric.ok_14_188_a4 Numeric.ok_14_188_a3 Numeric.ok_14_188_a2 Numeric.ok_14_188_b4 Numeric.ok_14_188_b3 Numeric.ok_14_188_b2
private theorem mean14_189 : core data14 dataPacked14 189 = true :=
  numericU189 Numeric.ok_14_189_a4 Numeric.ok_14_189_a3 Numeric.ok_14_189_a2 Numeric.ok_14_189_b4 Numeric.ok_14_189_b3 Numeric.ok_14_189_b2
private theorem mean14_190 : core data14 dataPacked14 190 = true :=
  numericU190 Numeric.ok_14_190_a4 Numeric.ok_14_190_a3 Numeric.ok_14_190_a2 Numeric.ok_14_190_b4 Numeric.ok_14_190_b3 Numeric.ok_14_190_b2
private theorem mean14_191 : core data14 dataPacked14 191 = true :=
  numericU191 Numeric.ok_14_191_a4 Numeric.ok_14_191_a3 Numeric.ok_14_191_a2 Numeric.ok_14_191_b4 Numeric.ok_14_191_b3 Numeric.ok_14_191_b2

theorem spanE14V184 : Segment data14 dataPacked14 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean14_184)
  (single mean14_185))
  (join 186 1 1
  (single mean14_186)
  (single mean14_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean14_188)
  (single mean14_189))
  (join 190 1 1
  (single mean14_190)
  (single mean14_191))))

private theorem mean14_192 : core data14 dataPacked14 192 = true :=
  numericU192 Numeric.ok_14_192_a4 Numeric.ok_14_192_a3 Numeric.ok_14_192_a2 Numeric.ok_14_192_b4 Numeric.ok_14_192_b3 Numeric.ok_14_192_b2
private theorem mean14_193 : core data14 dataPacked14 193 = true :=
  numericU193 Numeric.ok_14_193_a4 Numeric.ok_14_193_a3 Numeric.ok_14_193_a2 Numeric.ok_14_193_b4 Numeric.ok_14_193_b3 Numeric.ok_14_193_b2
private theorem mean14_194 : core data14 dataPacked14 194 = true :=
  numericU194 Numeric.ok_14_194_a4 Numeric.ok_14_194_a3 Numeric.ok_14_194_a2 Numeric.ok_14_194_b4 Numeric.ok_14_194_b3 Numeric.ok_14_194_b2
private theorem mean14_195 : core data14 dataPacked14 195 = true :=
  numericU195 Numeric.ok_14_195_a4 Numeric.ok_14_195_a3 Numeric.ok_14_195_a2 Numeric.ok_14_195_b4 Numeric.ok_14_195_b3 Numeric.ok_14_195_b2
private theorem mean14_196 : core data14 dataPacked14 196 = true :=
  numericU196 Numeric.ok_14_196_a4 Numeric.ok_14_196_a3 Numeric.ok_14_196_a2 Numeric.ok_14_196_b4 Numeric.ok_14_196_b3 Numeric.ok_14_196_b2
private theorem mean14_197 : core data14 dataPacked14 197 = true :=
  numericU197 Numeric.ok_14_197_a4 Numeric.ok_14_197_a3 Numeric.ok_14_197_a2 Numeric.ok_14_197_b4 Numeric.ok_14_197_b3 Numeric.ok_14_197_b2
private theorem mean14_198 : core data14 dataPacked14 198 = true :=
  numericU198 Numeric.ok_14_198_a4 Numeric.ok_14_198_a3 Numeric.ok_14_198_a2 Numeric.ok_14_198_b4 Numeric.ok_14_198_b3 Numeric.ok_14_198_b2
private theorem mean14_199 : core data14 dataPacked14 199 = true :=
  numericU199 Numeric.ok_14_199_a4 Numeric.ok_14_199_a3 Numeric.ok_14_199_a2 Numeric.ok_14_199_b4 Numeric.ok_14_199_b3 Numeric.ok_14_199_b2

theorem spanE14V192 : Segment data14 dataPacked14 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean14_192)
  (single mean14_193))
  (join 194 1 1
  (single mean14_194)
  (single mean14_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean14_196)
  (single mean14_197))
  (join 198 1 1
  (single mean14_198)
  (single mean14_199))))

private theorem mean14_200 : core data14 dataPacked14 200 = true :=
  numericU200 Numeric.ok_14_200_a4 Numeric.ok_14_200_a3 Numeric.ok_14_200_b4 Numeric.ok_14_200_b3
private theorem mean14_201 : core data14 dataPacked14 201 = true :=
  numericU201 Numeric.ok_14_201_a4 Numeric.ok_14_201_a3 Numeric.ok_14_201_b4 Numeric.ok_14_201_b3
private theorem mean14_202 : core data14 dataPacked14 202 = true :=
  numericU202 Numeric.ok_14_202_a4 Numeric.ok_14_202_a3 Numeric.ok_14_202_b4 Numeric.ok_14_202_b3
private theorem mean14_203 : core data14 dataPacked14 203 = true :=
  numericU203 Numeric.ok_14_203_a4 Numeric.ok_14_203_a3 Numeric.ok_14_203_b4 Numeric.ok_14_203_b3
private theorem mean14_204 : core data14 dataPacked14 204 = true :=
  numericU204 Numeric.ok_14_204_a4 Numeric.ok_14_204_a3 Numeric.ok_14_204_b4 Numeric.ok_14_204_b3
private theorem mean14_205 : core data14 dataPacked14 205 = true :=
  numericU205 Numeric.ok_14_205_a4 Numeric.ok_14_205_a3 Numeric.ok_14_205_b4 Numeric.ok_14_205_b3
private theorem mean14_206 : core data14 dataPacked14 206 = true :=
  numericU206 Numeric.ok_14_206_a4 Numeric.ok_14_206_a3 Numeric.ok_14_206_b4 Numeric.ok_14_206_b3
private theorem mean14_207 : core data14 dataPacked14 207 = true :=
  numericU207 Numeric.ok_14_207_a4 Numeric.ok_14_207_a3 Numeric.ok_14_207_b4 Numeric.ok_14_207_b3

theorem spanE14V200 : Segment data14 dataPacked14 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean14_200)
  (single mean14_201))
  (join 202 1 1
  (single mean14_202)
  (single mean14_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean14_204)
  (single mean14_205))
  (join 206 1 1
  (single mean14_206)
  (single mean14_207))))

private theorem mean14_208 : core data14 dataPacked14 208 = true :=
  numericU208 Numeric.ok_14_208_a4 Numeric.ok_14_208_a3 Numeric.ok_14_208_b4 Numeric.ok_14_208_b3
private theorem mean14_209 : core data14 dataPacked14 209 = true :=
  numericU209 Numeric.ok_14_209_a4 Numeric.ok_14_209_a3 Numeric.ok_14_209_b4 Numeric.ok_14_209_b3
private theorem mean14_210 : core data14 dataPacked14 210 = true :=
  numericU210 Numeric.ok_14_210_a4 Numeric.ok_14_210_a3 Numeric.ok_14_210_b4 Numeric.ok_14_210_b3
private theorem mean14_211 : core data14 dataPacked14 211 = true :=
  numericU211 Numeric.ok_14_211_a4 Numeric.ok_14_211_a3 Numeric.ok_14_211_b4 Numeric.ok_14_211_b3
private theorem mean14_212 : core data14 dataPacked14 212 = true :=
  numericU212 Numeric.ok_14_212_a4 Numeric.ok_14_212_a3 Numeric.ok_14_212_b4 Numeric.ok_14_212_b3
private theorem mean14_213 : core data14 dataPacked14 213 = true :=
  numericU213 Numeric.ok_14_213_a4 Numeric.ok_14_213_a3 Numeric.ok_14_213_b4 Numeric.ok_14_213_b3
private theorem mean14_214 : core data14 dataPacked14 214 = true :=
  numericU214 Numeric.ok_14_214_a4 Numeric.ok_14_214_a3 Numeric.ok_14_214_b4 Numeric.ok_14_214_b3
private theorem mean14_215 : core data14 dataPacked14 215 = true :=
  numericU215 Numeric.ok_14_215_a4 Numeric.ok_14_215_a3 Numeric.ok_14_215_b4 Numeric.ok_14_215_b3

theorem spanE14V208 : Segment data14 dataPacked14 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean14_208)
  (single mean14_209))
  (join 210 1 1
  (single mean14_210)
  (single mean14_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean14_212)
  (single mean14_213))
  (join 214 1 1
  (single mean14_214)
  (single mean14_215))))

private theorem mean14_216 : core data14 dataPacked14 216 = true :=
  numericU216 Numeric.ok_14_216_a4 Numeric.ok_14_216_a3 Numeric.ok_14_216_b4 Numeric.ok_14_216_b3
private theorem mean14_217 : core data14 dataPacked14 217 = true :=
  numericU217 Numeric.ok_14_217_a4 Numeric.ok_14_217_a3 Numeric.ok_14_217_b4 Numeric.ok_14_217_b3
private theorem mean14_218 : core data14 dataPacked14 218 = true :=
  numericU218 Numeric.ok_14_218_a4 Numeric.ok_14_218_a3 Numeric.ok_14_218_b4 Numeric.ok_14_218_b3
private theorem mean14_219 : core data14 dataPacked14 219 = true :=
  numericU219 Numeric.ok_14_219_a4 Numeric.ok_14_219_a3 Numeric.ok_14_219_b4 Numeric.ok_14_219_b3
private theorem mean14_220 : core data14 dataPacked14 220 = true :=
  numericU220 Numeric.ok_14_220_a4 Numeric.ok_14_220_a3 Numeric.ok_14_220_b4 Numeric.ok_14_220_b3
private theorem mean14_221 : core data14 dataPacked14 221 = true :=
  numericU221 Numeric.ok_14_221_a4 Numeric.ok_14_221_a3 Numeric.ok_14_221_b4 Numeric.ok_14_221_b3
private theorem mean14_222 : core data14 dataPacked14 222 = true :=
  numericU222 Numeric.ok_14_222_a4 Numeric.ok_14_222_a3 Numeric.ok_14_222_b4 Numeric.ok_14_222_b3
private theorem mean14_223 : core data14 dataPacked14 223 = true :=
  numericU223 Numeric.ok_14_223_a4 Numeric.ok_14_223_a3 Numeric.ok_14_223_b4 Numeric.ok_14_223_b3

theorem spanE14V216 : Segment data14 dataPacked14 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean14_216)
  (single mean14_217))
  (join 218 1 1
  (single mean14_218)
  (single mean14_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean14_220)
  (single mean14_221))
  (join 222 1 1
  (single mean14_222)
  (single mean14_223))))

private theorem mean14_224 : core data14 dataPacked14 224 = true :=
  numericU224 Numeric.ok_14_224_a4 Numeric.ok_14_224_a3 Numeric.ok_14_224_b4 Numeric.ok_14_224_b3
private theorem mean14_225 : core data14 dataPacked14 225 = true :=
  numericU225 Numeric.ok_14_225_a4 Numeric.ok_14_225_a3 Numeric.ok_14_225_b4 Numeric.ok_14_225_b3
private theorem mean14_226 : core data14 dataPacked14 226 = true :=
  numericU226 Numeric.ok_14_226_a4 Numeric.ok_14_226_a3 Numeric.ok_14_226_b4 Numeric.ok_14_226_b3
private theorem mean14_227 : core data14 dataPacked14 227 = true :=
  numericU227 Numeric.ok_14_227_a4 Numeric.ok_14_227_a3 Numeric.ok_14_227_b4 Numeric.ok_14_227_b3
private theorem mean14_228 : core data14 dataPacked14 228 = true :=
  numericU228 Numeric.ok_14_228_a4 Numeric.ok_14_228_a3 Numeric.ok_14_228_b4 Numeric.ok_14_228_b3
private theorem mean14_229 : core data14 dataPacked14 229 = true :=
  numericU229 Numeric.ok_14_229_a4 Numeric.ok_14_229_a3 Numeric.ok_14_229_b4 Numeric.ok_14_229_b3
private theorem mean14_230 : core data14 dataPacked14 230 = true :=
  numericU230 Numeric.ok_14_230_a4 Numeric.ok_14_230_a3 Numeric.ok_14_230_b4 Numeric.ok_14_230_b3
private theorem mean14_231 : core data14 dataPacked14 231 = true :=
  numericU231 Numeric.ok_14_231_a4 Numeric.ok_14_231_a3 Numeric.ok_14_231_b4 Numeric.ok_14_231_b3

theorem spanE14V224 : Segment data14 dataPacked14 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean14_224)
  (single mean14_225))
  (join 226 1 1
  (single mean14_226)
  (single mean14_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean14_228)
  (single mean14_229))
  (join 230 1 1
  (single mean14_230)
  (single mean14_231))))

private theorem mean14_232 : core data14 dataPacked14 232 = true :=
  numericU232 Numeric.ok_14_232_a4 Numeric.ok_14_232_a3 Numeric.ok_14_232_b4 Numeric.ok_14_232_b3
private theorem mean14_233 : core data14 dataPacked14 233 = true :=
  numericU233 Numeric.ok_14_233_a4 Numeric.ok_14_233_a3 Numeric.ok_14_233_b4 Numeric.ok_14_233_b3
private theorem mean14_234 : core data14 dataPacked14 234 = true :=
  numericU234 Numeric.ok_14_234_a4 Numeric.ok_14_234_a3 Numeric.ok_14_234_b4 Numeric.ok_14_234_b3
private theorem mean14_235 : core data14 dataPacked14 235 = true :=
  numericU235 Numeric.ok_14_235_a4 Numeric.ok_14_235_a3 Numeric.ok_14_235_b4 Numeric.ok_14_235_b3
private theorem mean14_236 : core data14 dataPacked14 236 = true :=
  numericU236 Numeric.ok_14_236_a4 Numeric.ok_14_236_a3 Numeric.ok_14_236_b4 Numeric.ok_14_236_b3
private theorem mean14_237 : core data14 dataPacked14 237 = true :=
  numericU237 Numeric.ok_14_237_a4 Numeric.ok_14_237_a3 Numeric.ok_14_237_b4 Numeric.ok_14_237_b3
private theorem mean14_238 : core data14 dataPacked14 238 = true :=
  numericU238 Numeric.ok_14_238_a4 Numeric.ok_14_238_a3 Numeric.ok_14_238_b4 Numeric.ok_14_238_b3
private theorem mean14_239 : core data14 dataPacked14 239 = true :=
  numericU239 Numeric.ok_14_239_a4 Numeric.ok_14_239_a3 Numeric.ok_14_239_b4 Numeric.ok_14_239_b3

theorem spanE14V232 : Segment data14 dataPacked14 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean14_232)
  (single mean14_233))
  (join 234 1 1
  (single mean14_234)
  (single mean14_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean14_236)
  (single mean14_237))
  (join 238 1 1
  (single mean14_238)
  (single mean14_239))))

private theorem mean14_240 : core data14 dataPacked14 240 = true :=
  numericU240 Numeric.ok_14_240_a4 Numeric.ok_14_240_a3 Numeric.ok_14_240_b4 Numeric.ok_14_240_b3
private theorem mean14_241 : core data14 dataPacked14 241 = true :=
  numericU241 Numeric.ok_14_241_a4 Numeric.ok_14_241_a3 Numeric.ok_14_241_b4 Numeric.ok_14_241_b3
private theorem mean14_242 : core data14 dataPacked14 242 = true :=
  numericU242 Numeric.ok_14_242_a4 Numeric.ok_14_242_a3 Numeric.ok_14_242_b4 Numeric.ok_14_242_b3
private theorem mean14_243 : core data14 dataPacked14 243 = true :=
  numericU243 Numeric.ok_14_243_a4 Numeric.ok_14_243_a3 Numeric.ok_14_243_b4 Numeric.ok_14_243_b3
private theorem mean14_244 : core data14 dataPacked14 244 = true :=
  numericU244 Numeric.ok_14_244_a4 Numeric.ok_14_244_a3 Numeric.ok_14_244_b4 Numeric.ok_14_244_b3
private theorem mean14_245 : core data14 dataPacked14 245 = true :=
  numericU245 Numeric.ok_14_245_a4 Numeric.ok_14_245_a3 Numeric.ok_14_245_b4 Numeric.ok_14_245_b3
private theorem mean14_246 : core data14 dataPacked14 246 = true :=
  numericU246 Numeric.ok_14_246_a4 Numeric.ok_14_246_a3 Numeric.ok_14_246_b4 Numeric.ok_14_246_b3
private theorem mean14_247 : core data14 dataPacked14 247 = true :=
  numericU247 Numeric.ok_14_247_a4 Numeric.ok_14_247_a3 Numeric.ok_14_247_b4 Numeric.ok_14_247_b3

theorem spanE14V240 : Segment data14 dataPacked14 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean14_240)
  (single mean14_241))
  (join 242 1 1
  (single mean14_242)
  (single mean14_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean14_244)
  (single mean14_245))
  (join 246 1 1
  (single mean14_246)
  (single mean14_247))))

private theorem mean14_248 : core data14 dataPacked14 248 = true :=
  numericU248 Numeric.ok_14_248_a4 Numeric.ok_14_248_a3 Numeric.ok_14_248_b4 Numeric.ok_14_248_b3
private theorem mean14_249 : core data14 dataPacked14 249 = true :=
  numericU249 Numeric.ok_14_249_a4 Numeric.ok_14_249_a3 Numeric.ok_14_249_b4 Numeric.ok_14_249_b3
private theorem mean14_250 : core data14 dataPacked14 250 = true :=
  numericU250 Numeric.ok_14_250_a4 Numeric.ok_14_250_a3 Numeric.ok_14_250_b4 Numeric.ok_14_250_b3
private theorem mean14_251 : core data14 dataPacked14 251 = true :=
  numericU251 Numeric.ok_14_251_a4 Numeric.ok_14_251_a3 Numeric.ok_14_251_b4 Numeric.ok_14_251_b3
private theorem mean14_252 : core data14 dataPacked14 252 = true :=
  numericU252 Numeric.ok_14_252_a4 Numeric.ok_14_252_a3 Numeric.ok_14_252_b4 Numeric.ok_14_252_b3
private theorem mean14_253 : core data14 dataPacked14 253 = true :=
  numericU253 Numeric.ok_14_253_a4 Numeric.ok_14_253_a3 Numeric.ok_14_253_b4 Numeric.ok_14_253_b3
private theorem mean14_254 : core data14 dataPacked14 254 = true :=
  numericU254 Numeric.ok_14_254_a4 Numeric.ok_14_254_a3 Numeric.ok_14_254_b4 Numeric.ok_14_254_b3
private theorem mean14_255 : core data14 dataPacked14 255 = true :=
  numericU255 Numeric.ok_14_255_a4 Numeric.ok_14_255_a3 Numeric.ok_14_255_b4 Numeric.ok_14_255_b3

theorem spanE14V248 : Segment data14 dataPacked14 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean14_248)
  (single mean14_249))
  (join 250 1 1
  (single mean14_250)
  (single mean14_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean14_252)
  (single mean14_253))
  (join 254 1 1
  (single mean14_254)
  (single mean14_255))))

private theorem mean14_256 : core data14 dataPacked14 256 = true :=
  numericU256 Numeric.ok_14_256_a4 Numeric.ok_14_256_a3 Numeric.ok_14_256_b4 Numeric.ok_14_256_b3
private theorem mean14_257 : core data14 dataPacked14 257 = true :=
  numericU257 Numeric.ok_14_257_a4 Numeric.ok_14_257_a3 Numeric.ok_14_257_b4 Numeric.ok_14_257_b3
private theorem mean14_258 : core data14 dataPacked14 258 = true :=
  numericU258 Numeric.ok_14_258_a4 Numeric.ok_14_258_a3 Numeric.ok_14_258_b4 Numeric.ok_14_258_b3
private theorem mean14_259 : core data14 dataPacked14 259 = true :=
  numericU259 Numeric.ok_14_259_a4 Numeric.ok_14_259_a3 Numeric.ok_14_259_b4 Numeric.ok_14_259_b3
private theorem mean14_260 : core data14 dataPacked14 260 = true :=
  numericU260 Numeric.ok_14_260_a4 Numeric.ok_14_260_a3 Numeric.ok_14_260_b4 Numeric.ok_14_260_b3
private theorem mean14_261 : core data14 dataPacked14 261 = true :=
  numericU261 Numeric.ok_14_261_a4 Numeric.ok_14_261_a3 Numeric.ok_14_261_b4 Numeric.ok_14_261_b3
private theorem mean14_262 : core data14 dataPacked14 262 = true :=
  numericU262 Numeric.ok_14_262_a4 Numeric.ok_14_262_a3 Numeric.ok_14_262_b4 Numeric.ok_14_262_b3
private theorem mean14_263 : core data14 dataPacked14 263 = true :=
  numericU263 Numeric.ok_14_263_a4 Numeric.ok_14_263_a3 Numeric.ok_14_263_b4 Numeric.ok_14_263_b3

theorem spanE14V256 : Segment data14 dataPacked14 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean14_256)
  (single mean14_257))
  (join 258 1 1
  (single mean14_258)
  (single mean14_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean14_260)
  (single mean14_261))
  (join 262 1 1
  (single mean14_262)
  (single mean14_263))))

private theorem mean14_264 : core data14 dataPacked14 264 = true :=
  numericU264 Numeric.ok_14_264_a4 Numeric.ok_14_264_a3 Numeric.ok_14_264_b4 Numeric.ok_14_264_b3
private theorem mean14_265 : core data14 dataPacked14 265 = true :=
  numericU265 Numeric.ok_14_265_a4 Numeric.ok_14_265_a3 Numeric.ok_14_265_b4 Numeric.ok_14_265_b3
private theorem mean14_266 : core data14 dataPacked14 266 = true :=
  numericU266 Numeric.ok_14_266_a4 Numeric.ok_14_266_a3 Numeric.ok_14_266_b4 Numeric.ok_14_266_b3
private theorem mean14_267 : core data14 dataPacked14 267 = true :=
  numericU267 Numeric.ok_14_267_a4 Numeric.ok_14_267_a3 Numeric.ok_14_267_b4 Numeric.ok_14_267_b3
private theorem mean14_268 : core data14 dataPacked14 268 = true :=
  numericU268 Numeric.ok_14_268_a4 Numeric.ok_14_268_a3 Numeric.ok_14_268_b4 Numeric.ok_14_268_b3
private theorem mean14_269 : core data14 dataPacked14 269 = true :=
  numericU269 Numeric.ok_14_269_a4 Numeric.ok_14_269_a3 Numeric.ok_14_269_b4 Numeric.ok_14_269_b3
private theorem mean14_270 : core data14 dataPacked14 270 = true :=
  numericU270 Numeric.ok_14_270_a4 Numeric.ok_14_270_a3 Numeric.ok_14_270_b4 Numeric.ok_14_270_b3
private theorem mean14_271 : core data14 dataPacked14 271 = true :=
  numericU271 Numeric.ok_14_271_a4 Numeric.ok_14_271_a3 Numeric.ok_14_271_b4 Numeric.ok_14_271_b3

theorem spanE14V264 : Segment data14 dataPacked14 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean14_264)
  (single mean14_265))
  (join 266 1 1
  (single mean14_266)
  (single mean14_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean14_268)
  (single mean14_269))
  (join 270 1 1
  (single mean14_270)
  (single mean14_271))))

private theorem mean14_272 : core data14 dataPacked14 272 = true :=
  numericU272 Numeric.ok_14_272_a4 Numeric.ok_14_272_a3 Numeric.ok_14_272_b4 Numeric.ok_14_272_b3
private theorem mean14_273 : core data14 dataPacked14 273 = true :=
  numericU273 Numeric.ok_14_273_a4 Numeric.ok_14_273_a3 Numeric.ok_14_273_b4 Numeric.ok_14_273_b3
private theorem mean14_274 : core data14 dataPacked14 274 = true :=
  numericU274 Numeric.ok_14_274_a4 Numeric.ok_14_274_a3 Numeric.ok_14_274_b4 Numeric.ok_14_274_b3
private theorem mean14_275 : core data14 dataPacked14 275 = true :=
  numericU275 Numeric.ok_14_275_a4 Numeric.ok_14_275_a3 Numeric.ok_14_275_b4 Numeric.ok_14_275_b3
private theorem mean14_276 : core data14 dataPacked14 276 = true :=
  numericU276 Numeric.ok_14_276_a4 Numeric.ok_14_276_a3 Numeric.ok_14_276_b4 Numeric.ok_14_276_b3
private theorem mean14_277 : core data14 dataPacked14 277 = true :=
  numericU277 Numeric.ok_14_277_a4 Numeric.ok_14_277_a3 Numeric.ok_14_277_b4 Numeric.ok_14_277_b3
private theorem mean14_278 : core data14 dataPacked14 278 = true :=
  numericU278 Numeric.ok_14_278_a4 Numeric.ok_14_278_a3 Numeric.ok_14_278_b4 Numeric.ok_14_278_b3
private theorem mean14_279 : core data14 dataPacked14 279 = true :=
  numericU279 Numeric.ok_14_279_a4 Numeric.ok_14_279_a3 Numeric.ok_14_279_b4 Numeric.ok_14_279_b3

theorem spanE14V272 : Segment data14 dataPacked14 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean14_272)
  (single mean14_273))
  (join 274 1 1
  (single mean14_274)
  (single mean14_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean14_276)
  (single mean14_277))
  (join 278 1 1
  (single mean14_278)
  (single mean14_279))))


end Reservations.Exterior.CertKernel.Ultra
