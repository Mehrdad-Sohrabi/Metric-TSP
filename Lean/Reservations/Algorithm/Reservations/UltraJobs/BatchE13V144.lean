import Reservations.UltraData13
import Reservations.TestU080
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E13V144
import Reservations.Numeric.E13V152
import Reservations.Numeric.E13V160
import Reservations.Numeric.E13V168
import Reservations.Numeric.E13V176
import Reservations.Numeric.E13V184
import Reservations.Numeric.E13V192
import Reservations.Numeric.E13V200
import Reservations.Numeric.E13V208
import Reservations.Numeric.E13V216
import Reservations.Numeric.E13V224
import Reservations.Numeric.E13V232
import Reservations.Numeric.E13V240
import Reservations.Numeric.E13V248
import Reservations.Numeric.E13V256

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean13_144 : core data13 dataPacked13 144 = true :=
  numericU144 Numeric.ok_13_144_a4 Numeric.ok_13_144_a3 Numeric.ok_13_144_a2 Numeric.ok_13_144_b4 Numeric.ok_13_144_b3 Numeric.ok_13_144_b2
private theorem mean13_145 : core data13 dataPacked13 145 = true :=
  numericU145 Numeric.ok_13_145_a4 Numeric.ok_13_145_a3 Numeric.ok_13_145_a2 Numeric.ok_13_145_b4 Numeric.ok_13_145_b3 Numeric.ok_13_145_b2
private theorem mean13_146 : core data13 dataPacked13 146 = true :=
  numericU146 Numeric.ok_13_146_a4 Numeric.ok_13_146_a3 Numeric.ok_13_146_a2 Numeric.ok_13_146_b4 Numeric.ok_13_146_b3 Numeric.ok_13_146_b2
private theorem mean13_147 : core data13 dataPacked13 147 = true :=
  numericU147 Numeric.ok_13_147_a4 Numeric.ok_13_147_a3 Numeric.ok_13_147_a2 Numeric.ok_13_147_b4 Numeric.ok_13_147_b3 Numeric.ok_13_147_b2
private theorem mean13_148 : core data13 dataPacked13 148 = true :=
  numericU148 Numeric.ok_13_148_a4 Numeric.ok_13_148_a3 Numeric.ok_13_148_a2 Numeric.ok_13_148_b4 Numeric.ok_13_148_b3 Numeric.ok_13_148_b2
private theorem mean13_149 : core data13 dataPacked13 149 = true :=
  numericU149 Numeric.ok_13_149_a4 Numeric.ok_13_149_a3 Numeric.ok_13_149_a2 Numeric.ok_13_149_b4 Numeric.ok_13_149_b3 Numeric.ok_13_149_b2
private theorem mean13_150 : core data13 dataPacked13 150 = true :=
  numericU150 Numeric.ok_13_150_a4 Numeric.ok_13_150_a3 Numeric.ok_13_150_a2 Numeric.ok_13_150_b4 Numeric.ok_13_150_b3 Numeric.ok_13_150_b2
private theorem mean13_151 : core data13 dataPacked13 151 = true :=
  numericU151 Numeric.ok_13_151_a4 Numeric.ok_13_151_a3 Numeric.ok_13_151_a2 Numeric.ok_13_151_b4 Numeric.ok_13_151_b3 Numeric.ok_13_151_b2

theorem spanE13V144 : Segment data13 dataPacked13 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean13_144)
  (single mean13_145))
  (join 146 1 1
  (single mean13_146)
  (single mean13_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean13_148)
  (single mean13_149))
  (join 150 1 1
  (single mean13_150)
  (single mean13_151))))

private theorem mean13_152 : core data13 dataPacked13 152 = true :=
  numericU152 Numeric.ok_13_152_a4 Numeric.ok_13_152_a3 Numeric.ok_13_152_a2 Numeric.ok_13_152_b4 Numeric.ok_13_152_b3 Numeric.ok_13_152_b2
private theorem mean13_153 : core data13 dataPacked13 153 = true :=
  numericU153 Numeric.ok_13_153_a4 Numeric.ok_13_153_a3 Numeric.ok_13_153_a2 Numeric.ok_13_153_b4 Numeric.ok_13_153_b3 Numeric.ok_13_153_b2
private theorem mean13_154 : core data13 dataPacked13 154 = true :=
  numericU154 Numeric.ok_13_154_a4 Numeric.ok_13_154_a3 Numeric.ok_13_154_a2 Numeric.ok_13_154_b4 Numeric.ok_13_154_b3 Numeric.ok_13_154_b2
private theorem mean13_155 : core data13 dataPacked13 155 = true :=
  numericU155 Numeric.ok_13_155_a4 Numeric.ok_13_155_a3 Numeric.ok_13_155_a2 Numeric.ok_13_155_b4 Numeric.ok_13_155_b3 Numeric.ok_13_155_b2
private theorem mean13_156 : core data13 dataPacked13 156 = true :=
  numericU156 Numeric.ok_13_156_a4 Numeric.ok_13_156_a3 Numeric.ok_13_156_a2 Numeric.ok_13_156_b4 Numeric.ok_13_156_b3 Numeric.ok_13_156_b2
private theorem mean13_157 : core data13 dataPacked13 157 = true :=
  numericU157 Numeric.ok_13_157_a4 Numeric.ok_13_157_a3 Numeric.ok_13_157_a2 Numeric.ok_13_157_b4 Numeric.ok_13_157_b3 Numeric.ok_13_157_b2
private theorem mean13_158 : core data13 dataPacked13 158 = true :=
  numericU158 Numeric.ok_13_158_a4 Numeric.ok_13_158_a3 Numeric.ok_13_158_a2 Numeric.ok_13_158_b4 Numeric.ok_13_158_b3 Numeric.ok_13_158_b2
private theorem mean13_159 : core data13 dataPacked13 159 = true :=
  numericU159 Numeric.ok_13_159_a4 Numeric.ok_13_159_a3 Numeric.ok_13_159_a2 Numeric.ok_13_159_b4 Numeric.ok_13_159_b3 Numeric.ok_13_159_b2

theorem spanE13V152 : Segment data13 dataPacked13 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean13_152)
  (single mean13_153))
  (join 154 1 1
  (single mean13_154)
  (single mean13_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean13_156)
  (single mean13_157))
  (join 158 1 1
  (single mean13_158)
  (single mean13_159))))

private theorem mean13_160 : core data13 dataPacked13 160 = true :=
  numericU160 Numeric.ok_13_160_a4 Numeric.ok_13_160_a3 Numeric.ok_13_160_a2 Numeric.ok_13_160_b4 Numeric.ok_13_160_b3 Numeric.ok_13_160_b2
private theorem mean13_161 : core data13 dataPacked13 161 = true :=
  numericU161 Numeric.ok_13_161_a4 Numeric.ok_13_161_a3 Numeric.ok_13_161_a2 Numeric.ok_13_161_b4 Numeric.ok_13_161_b3 Numeric.ok_13_161_b2
private theorem mean13_162 : core data13 dataPacked13 162 = true :=
  numericU162 Numeric.ok_13_162_a4 Numeric.ok_13_162_a3 Numeric.ok_13_162_a2 Numeric.ok_13_162_b4 Numeric.ok_13_162_b3 Numeric.ok_13_162_b2
private theorem mean13_163 : core data13 dataPacked13 163 = true :=
  numericU163 Numeric.ok_13_163_a4 Numeric.ok_13_163_a3 Numeric.ok_13_163_a2 Numeric.ok_13_163_b4 Numeric.ok_13_163_b3 Numeric.ok_13_163_b2
private theorem mean13_164 : core data13 dataPacked13 164 = true :=
  numericU164 Numeric.ok_13_164_a4 Numeric.ok_13_164_a3 Numeric.ok_13_164_a2 Numeric.ok_13_164_b4 Numeric.ok_13_164_b3 Numeric.ok_13_164_b2
private theorem mean13_165 : core data13 dataPacked13 165 = true :=
  numericU165 Numeric.ok_13_165_a4 Numeric.ok_13_165_a3 Numeric.ok_13_165_a2 Numeric.ok_13_165_b4 Numeric.ok_13_165_b3 Numeric.ok_13_165_b2
private theorem mean13_166 : core data13 dataPacked13 166 = true :=
  numericU166 Numeric.ok_13_166_a4 Numeric.ok_13_166_a3 Numeric.ok_13_166_a2 Numeric.ok_13_166_b4 Numeric.ok_13_166_b3 Numeric.ok_13_166_b2
private theorem mean13_167 : core data13 dataPacked13 167 = true :=
  numericU167 Numeric.ok_13_167_a4 Numeric.ok_13_167_a3 Numeric.ok_13_167_a2 Numeric.ok_13_167_b4 Numeric.ok_13_167_b3 Numeric.ok_13_167_b2

theorem spanE13V160 : Segment data13 dataPacked13 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean13_160)
  (single mean13_161))
  (join 162 1 1
  (single mean13_162)
  (single mean13_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean13_164)
  (single mean13_165))
  (join 166 1 1
  (single mean13_166)
  (single mean13_167))))

private theorem mean13_168 : core data13 dataPacked13 168 = true :=
  numericU168 Numeric.ok_13_168_a4 Numeric.ok_13_168_a3 Numeric.ok_13_168_a2 Numeric.ok_13_168_b4 Numeric.ok_13_168_b3 Numeric.ok_13_168_b2
private theorem mean13_169 : core data13 dataPacked13 169 = true :=
  numericU169 Numeric.ok_13_169_a4 Numeric.ok_13_169_a3 Numeric.ok_13_169_a2 Numeric.ok_13_169_b4 Numeric.ok_13_169_b3 Numeric.ok_13_169_b2
private theorem mean13_170 : core data13 dataPacked13 170 = true :=
  numericU170 Numeric.ok_13_170_a4 Numeric.ok_13_170_a3 Numeric.ok_13_170_a2 Numeric.ok_13_170_b4 Numeric.ok_13_170_b3 Numeric.ok_13_170_b2
private theorem mean13_171 : core data13 dataPacked13 171 = true :=
  numericU171 Numeric.ok_13_171_a4 Numeric.ok_13_171_a3 Numeric.ok_13_171_a2 Numeric.ok_13_171_b4 Numeric.ok_13_171_b3 Numeric.ok_13_171_b2
private theorem mean13_172 : core data13 dataPacked13 172 = true :=
  numericU172 Numeric.ok_13_172_a4 Numeric.ok_13_172_a3 Numeric.ok_13_172_a2 Numeric.ok_13_172_b4 Numeric.ok_13_172_b3 Numeric.ok_13_172_b2
private theorem mean13_173 : core data13 dataPacked13 173 = true :=
  numericU173 Numeric.ok_13_173_a4 Numeric.ok_13_173_a3 Numeric.ok_13_173_a2 Numeric.ok_13_173_b4 Numeric.ok_13_173_b3 Numeric.ok_13_173_b2
private theorem mean13_174 : core data13 dataPacked13 174 = true :=
  numericU174 Numeric.ok_13_174_a4 Numeric.ok_13_174_a3 Numeric.ok_13_174_a2 Numeric.ok_13_174_b4 Numeric.ok_13_174_b3 Numeric.ok_13_174_b2
private theorem mean13_175 : core data13 dataPacked13 175 = true :=
  numericU175 Numeric.ok_13_175_a4 Numeric.ok_13_175_a3 Numeric.ok_13_175_a2 Numeric.ok_13_175_b4 Numeric.ok_13_175_b3 Numeric.ok_13_175_b2

theorem spanE13V168 : Segment data13 dataPacked13 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean13_168)
  (single mean13_169))
  (join 170 1 1
  (single mean13_170)
  (single mean13_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean13_172)
  (single mean13_173))
  (join 174 1 1
  (single mean13_174)
  (single mean13_175))))

private theorem mean13_176 : core data13 dataPacked13 176 = true :=
  numericU176 Numeric.ok_13_176_a4 Numeric.ok_13_176_a3 Numeric.ok_13_176_a2 Numeric.ok_13_176_b4 Numeric.ok_13_176_b3 Numeric.ok_13_176_b2
private theorem mean13_177 : core data13 dataPacked13 177 = true :=
  numericU177 Numeric.ok_13_177_a4 Numeric.ok_13_177_a3 Numeric.ok_13_177_a2 Numeric.ok_13_177_b4 Numeric.ok_13_177_b3 Numeric.ok_13_177_b2
private theorem mean13_178 : core data13 dataPacked13 178 = true :=
  numericU178 Numeric.ok_13_178_a4 Numeric.ok_13_178_a3 Numeric.ok_13_178_a2 Numeric.ok_13_178_b4 Numeric.ok_13_178_b3 Numeric.ok_13_178_b2
private theorem mean13_179 : core data13 dataPacked13 179 = true :=
  numericU179 Numeric.ok_13_179_a4 Numeric.ok_13_179_a3 Numeric.ok_13_179_a2 Numeric.ok_13_179_b4 Numeric.ok_13_179_b3 Numeric.ok_13_179_b2
private theorem mean13_180 : core data13 dataPacked13 180 = true :=
  numericU180 Numeric.ok_13_180_a4 Numeric.ok_13_180_a3 Numeric.ok_13_180_a2 Numeric.ok_13_180_b4 Numeric.ok_13_180_b3 Numeric.ok_13_180_b2
private theorem mean13_181 : core data13 dataPacked13 181 = true :=
  numericU181 Numeric.ok_13_181_a4 Numeric.ok_13_181_a3 Numeric.ok_13_181_a2 Numeric.ok_13_181_b4 Numeric.ok_13_181_b3 Numeric.ok_13_181_b2
private theorem mean13_182 : core data13 dataPacked13 182 = true :=
  numericU182 Numeric.ok_13_182_a4 Numeric.ok_13_182_a3 Numeric.ok_13_182_a2 Numeric.ok_13_182_b4 Numeric.ok_13_182_b3 Numeric.ok_13_182_b2
private theorem mean13_183 : core data13 dataPacked13 183 = true :=
  numericU183 Numeric.ok_13_183_a4 Numeric.ok_13_183_a3 Numeric.ok_13_183_a2 Numeric.ok_13_183_b4 Numeric.ok_13_183_b3 Numeric.ok_13_183_b2

theorem spanE13V176 : Segment data13 dataPacked13 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean13_176)
  (single mean13_177))
  (join 178 1 1
  (single mean13_178)
  (single mean13_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean13_180)
  (single mean13_181))
  (join 182 1 1
  (single mean13_182)
  (single mean13_183))))

private theorem mean13_184 : core data13 dataPacked13 184 = true :=
  numericU184 Numeric.ok_13_184_a4 Numeric.ok_13_184_a3 Numeric.ok_13_184_a2 Numeric.ok_13_184_b4 Numeric.ok_13_184_b3 Numeric.ok_13_184_b2
private theorem mean13_185 : core data13 dataPacked13 185 = true :=
  numericU185 Numeric.ok_13_185_a4 Numeric.ok_13_185_a3 Numeric.ok_13_185_a2 Numeric.ok_13_185_b4 Numeric.ok_13_185_b3 Numeric.ok_13_185_b2
private theorem mean13_186 : core data13 dataPacked13 186 = true :=
  numericU186 Numeric.ok_13_186_a4 Numeric.ok_13_186_a3 Numeric.ok_13_186_a2 Numeric.ok_13_186_b4 Numeric.ok_13_186_b3 Numeric.ok_13_186_b2
private theorem mean13_187 : core data13 dataPacked13 187 = true :=
  numericU187 Numeric.ok_13_187_a4 Numeric.ok_13_187_a3 Numeric.ok_13_187_a2 Numeric.ok_13_187_b4 Numeric.ok_13_187_b3 Numeric.ok_13_187_b2
private theorem mean13_188 : core data13 dataPacked13 188 = true :=
  numericU188 Numeric.ok_13_188_a4 Numeric.ok_13_188_a3 Numeric.ok_13_188_a2 Numeric.ok_13_188_b4 Numeric.ok_13_188_b3 Numeric.ok_13_188_b2
private theorem mean13_189 : core data13 dataPacked13 189 = true :=
  numericU189 Numeric.ok_13_189_a4 Numeric.ok_13_189_a3 Numeric.ok_13_189_a2 Numeric.ok_13_189_b4 Numeric.ok_13_189_b3 Numeric.ok_13_189_b2
private theorem mean13_190 : core data13 dataPacked13 190 = true :=
  numericU190 Numeric.ok_13_190_a4 Numeric.ok_13_190_a3 Numeric.ok_13_190_a2 Numeric.ok_13_190_b4 Numeric.ok_13_190_b3 Numeric.ok_13_190_b2
private theorem mean13_191 : core data13 dataPacked13 191 = true :=
  numericU191 Numeric.ok_13_191_a4 Numeric.ok_13_191_a3 Numeric.ok_13_191_a2 Numeric.ok_13_191_b4 Numeric.ok_13_191_b3 Numeric.ok_13_191_b2

theorem spanE13V184 : Segment data13 dataPacked13 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean13_184)
  (single mean13_185))
  (join 186 1 1
  (single mean13_186)
  (single mean13_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean13_188)
  (single mean13_189))
  (join 190 1 1
  (single mean13_190)
  (single mean13_191))))

private theorem mean13_192 : core data13 dataPacked13 192 = true :=
  numericU192 Numeric.ok_13_192_a4 Numeric.ok_13_192_a3 Numeric.ok_13_192_a2 Numeric.ok_13_192_b4 Numeric.ok_13_192_b3 Numeric.ok_13_192_b2
private theorem mean13_193 : core data13 dataPacked13 193 = true :=
  numericU193 Numeric.ok_13_193_a4 Numeric.ok_13_193_a3 Numeric.ok_13_193_a2 Numeric.ok_13_193_b4 Numeric.ok_13_193_b3 Numeric.ok_13_193_b2
private theorem mean13_194 : core data13 dataPacked13 194 = true :=
  numericU194 Numeric.ok_13_194_a4 Numeric.ok_13_194_a3 Numeric.ok_13_194_a2 Numeric.ok_13_194_b4 Numeric.ok_13_194_b3 Numeric.ok_13_194_b2
private theorem mean13_195 : core data13 dataPacked13 195 = true :=
  numericU195 Numeric.ok_13_195_a4 Numeric.ok_13_195_a3 Numeric.ok_13_195_a2 Numeric.ok_13_195_b4 Numeric.ok_13_195_b3 Numeric.ok_13_195_b2
private theorem mean13_196 : core data13 dataPacked13 196 = true :=
  numericU196 Numeric.ok_13_196_a4 Numeric.ok_13_196_a3 Numeric.ok_13_196_a2 Numeric.ok_13_196_b4 Numeric.ok_13_196_b3 Numeric.ok_13_196_b2
private theorem mean13_197 : core data13 dataPacked13 197 = true :=
  numericU197 Numeric.ok_13_197_a4 Numeric.ok_13_197_a3 Numeric.ok_13_197_a2 Numeric.ok_13_197_b4 Numeric.ok_13_197_b3 Numeric.ok_13_197_b2
private theorem mean13_198 : core data13 dataPacked13 198 = true :=
  numericU198 Numeric.ok_13_198_a4 Numeric.ok_13_198_a3 Numeric.ok_13_198_a2 Numeric.ok_13_198_b4 Numeric.ok_13_198_b3 Numeric.ok_13_198_b2
private theorem mean13_199 : core data13 dataPacked13 199 = true :=
  numericU199 Numeric.ok_13_199_a4 Numeric.ok_13_199_a3 Numeric.ok_13_199_a2 Numeric.ok_13_199_b4 Numeric.ok_13_199_b3 Numeric.ok_13_199_b2

theorem spanE13V192 : Segment data13 dataPacked13 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean13_192)
  (single mean13_193))
  (join 194 1 1
  (single mean13_194)
  (single mean13_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean13_196)
  (single mean13_197))
  (join 198 1 1
  (single mean13_198)
  (single mean13_199))))

private theorem mean13_200 : core data13 dataPacked13 200 = true :=
  numericU200 Numeric.ok_13_200_a4 Numeric.ok_13_200_a3 Numeric.ok_13_200_b4 Numeric.ok_13_200_b3
private theorem mean13_201 : core data13 dataPacked13 201 = true :=
  numericU201 Numeric.ok_13_201_a4 Numeric.ok_13_201_a3 Numeric.ok_13_201_b4 Numeric.ok_13_201_b3
private theorem mean13_202 : core data13 dataPacked13 202 = true :=
  numericU202 Numeric.ok_13_202_a4 Numeric.ok_13_202_a3 Numeric.ok_13_202_b4 Numeric.ok_13_202_b3
private theorem mean13_203 : core data13 dataPacked13 203 = true :=
  numericU203 Numeric.ok_13_203_a4 Numeric.ok_13_203_a3 Numeric.ok_13_203_b4 Numeric.ok_13_203_b3
private theorem mean13_204 : core data13 dataPacked13 204 = true :=
  numericU204 Numeric.ok_13_204_a4 Numeric.ok_13_204_a3 Numeric.ok_13_204_b4 Numeric.ok_13_204_b3
private theorem mean13_205 : core data13 dataPacked13 205 = true :=
  numericU205 Numeric.ok_13_205_a4 Numeric.ok_13_205_a3 Numeric.ok_13_205_b4 Numeric.ok_13_205_b3
private theorem mean13_206 : core data13 dataPacked13 206 = true :=
  numericU206 Numeric.ok_13_206_a4 Numeric.ok_13_206_a3 Numeric.ok_13_206_b4 Numeric.ok_13_206_b3
private theorem mean13_207 : core data13 dataPacked13 207 = true :=
  numericU207 Numeric.ok_13_207_a4 Numeric.ok_13_207_a3 Numeric.ok_13_207_b4 Numeric.ok_13_207_b3

theorem spanE13V200 : Segment data13 dataPacked13 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean13_200)
  (single mean13_201))
  (join 202 1 1
  (single mean13_202)
  (single mean13_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean13_204)
  (single mean13_205))
  (join 206 1 1
  (single mean13_206)
  (single mean13_207))))

private theorem mean13_208 : core data13 dataPacked13 208 = true :=
  numericU208 Numeric.ok_13_208_a4 Numeric.ok_13_208_a3 Numeric.ok_13_208_b4 Numeric.ok_13_208_b3
private theorem mean13_209 : core data13 dataPacked13 209 = true :=
  numericU209 Numeric.ok_13_209_a4 Numeric.ok_13_209_a3 Numeric.ok_13_209_b4 Numeric.ok_13_209_b3
private theorem mean13_210 : core data13 dataPacked13 210 = true :=
  numericU210 Numeric.ok_13_210_a4 Numeric.ok_13_210_a3 Numeric.ok_13_210_b4 Numeric.ok_13_210_b3
private theorem mean13_211 : core data13 dataPacked13 211 = true :=
  numericU211 Numeric.ok_13_211_a4 Numeric.ok_13_211_a3 Numeric.ok_13_211_b4 Numeric.ok_13_211_b3
private theorem mean13_212 : core data13 dataPacked13 212 = true :=
  numericU212 Numeric.ok_13_212_a4 Numeric.ok_13_212_a3 Numeric.ok_13_212_b4 Numeric.ok_13_212_b3
private theorem mean13_213 : core data13 dataPacked13 213 = true :=
  numericU213 Numeric.ok_13_213_a4 Numeric.ok_13_213_a3 Numeric.ok_13_213_b4 Numeric.ok_13_213_b3
private theorem mean13_214 : core data13 dataPacked13 214 = true :=
  numericU214 Numeric.ok_13_214_a4 Numeric.ok_13_214_a3 Numeric.ok_13_214_b4 Numeric.ok_13_214_b3
private theorem mean13_215 : core data13 dataPacked13 215 = true :=
  numericU215 Numeric.ok_13_215_a4 Numeric.ok_13_215_a3 Numeric.ok_13_215_b4 Numeric.ok_13_215_b3

theorem spanE13V208 : Segment data13 dataPacked13 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean13_208)
  (single mean13_209))
  (join 210 1 1
  (single mean13_210)
  (single mean13_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean13_212)
  (single mean13_213))
  (join 214 1 1
  (single mean13_214)
  (single mean13_215))))

private theorem mean13_216 : core data13 dataPacked13 216 = true :=
  numericU216 Numeric.ok_13_216_a4 Numeric.ok_13_216_a3 Numeric.ok_13_216_b4 Numeric.ok_13_216_b3
private theorem mean13_217 : core data13 dataPacked13 217 = true :=
  numericU217 Numeric.ok_13_217_a4 Numeric.ok_13_217_a3 Numeric.ok_13_217_b4 Numeric.ok_13_217_b3
private theorem mean13_218 : core data13 dataPacked13 218 = true :=
  numericU218 Numeric.ok_13_218_a4 Numeric.ok_13_218_a3 Numeric.ok_13_218_b4 Numeric.ok_13_218_b3
private theorem mean13_219 : core data13 dataPacked13 219 = true :=
  numericU219 Numeric.ok_13_219_a4 Numeric.ok_13_219_a3 Numeric.ok_13_219_b4 Numeric.ok_13_219_b3
private theorem mean13_220 : core data13 dataPacked13 220 = true :=
  numericU220 Numeric.ok_13_220_a4 Numeric.ok_13_220_a3 Numeric.ok_13_220_b4 Numeric.ok_13_220_b3
private theorem mean13_221 : core data13 dataPacked13 221 = true :=
  numericU221 Numeric.ok_13_221_a4 Numeric.ok_13_221_a3 Numeric.ok_13_221_b4 Numeric.ok_13_221_b3
private theorem mean13_222 : core data13 dataPacked13 222 = true :=
  numericU222 Numeric.ok_13_222_a4 Numeric.ok_13_222_a3 Numeric.ok_13_222_b4 Numeric.ok_13_222_b3
private theorem mean13_223 : core data13 dataPacked13 223 = true :=
  numericU223 Numeric.ok_13_223_a4 Numeric.ok_13_223_a3 Numeric.ok_13_223_b4 Numeric.ok_13_223_b3

theorem spanE13V216 : Segment data13 dataPacked13 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean13_216)
  (single mean13_217))
  (join 218 1 1
  (single mean13_218)
  (single mean13_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean13_220)
  (single mean13_221))
  (join 222 1 1
  (single mean13_222)
  (single mean13_223))))

private theorem mean13_224 : core data13 dataPacked13 224 = true :=
  numericU224 Numeric.ok_13_224_a4 Numeric.ok_13_224_a3 Numeric.ok_13_224_b4 Numeric.ok_13_224_b3
private theorem mean13_225 : core data13 dataPacked13 225 = true :=
  numericU225 Numeric.ok_13_225_a4 Numeric.ok_13_225_a3 Numeric.ok_13_225_b4 Numeric.ok_13_225_b3
private theorem mean13_226 : core data13 dataPacked13 226 = true :=
  numericU226 Numeric.ok_13_226_a4 Numeric.ok_13_226_a3 Numeric.ok_13_226_b4 Numeric.ok_13_226_b3
private theorem mean13_227 : core data13 dataPacked13 227 = true :=
  numericU227 Numeric.ok_13_227_a4 Numeric.ok_13_227_a3 Numeric.ok_13_227_b4 Numeric.ok_13_227_b3
private theorem mean13_228 : core data13 dataPacked13 228 = true :=
  numericU228 Numeric.ok_13_228_a4 Numeric.ok_13_228_a3 Numeric.ok_13_228_b4 Numeric.ok_13_228_b3
private theorem mean13_229 : core data13 dataPacked13 229 = true :=
  numericU229 Numeric.ok_13_229_a4 Numeric.ok_13_229_a3 Numeric.ok_13_229_b4 Numeric.ok_13_229_b3
private theorem mean13_230 : core data13 dataPacked13 230 = true :=
  numericU230 Numeric.ok_13_230_a4 Numeric.ok_13_230_a3 Numeric.ok_13_230_b4 Numeric.ok_13_230_b3
private theorem mean13_231 : core data13 dataPacked13 231 = true :=
  numericU231 Numeric.ok_13_231_a4 Numeric.ok_13_231_a3 Numeric.ok_13_231_b4 Numeric.ok_13_231_b3

theorem spanE13V224 : Segment data13 dataPacked13 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean13_224)
  (single mean13_225))
  (join 226 1 1
  (single mean13_226)
  (single mean13_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean13_228)
  (single mean13_229))
  (join 230 1 1
  (single mean13_230)
  (single mean13_231))))

private theorem mean13_232 : core data13 dataPacked13 232 = true :=
  numericU232 Numeric.ok_13_232_a4 Numeric.ok_13_232_a3 Numeric.ok_13_232_b4 Numeric.ok_13_232_b3
private theorem mean13_233 : core data13 dataPacked13 233 = true :=
  numericU233 Numeric.ok_13_233_a4 Numeric.ok_13_233_a3 Numeric.ok_13_233_b4 Numeric.ok_13_233_b3
private theorem mean13_234 : core data13 dataPacked13 234 = true :=
  numericU234 Numeric.ok_13_234_a4 Numeric.ok_13_234_a3 Numeric.ok_13_234_b4 Numeric.ok_13_234_b3
private theorem mean13_235 : core data13 dataPacked13 235 = true :=
  numericU235 Numeric.ok_13_235_a4 Numeric.ok_13_235_a3 Numeric.ok_13_235_b4 Numeric.ok_13_235_b3
private theorem mean13_236 : core data13 dataPacked13 236 = true :=
  numericU236 Numeric.ok_13_236_a4 Numeric.ok_13_236_a3 Numeric.ok_13_236_b4 Numeric.ok_13_236_b3
private theorem mean13_237 : core data13 dataPacked13 237 = true :=
  numericU237 Numeric.ok_13_237_a4 Numeric.ok_13_237_a3 Numeric.ok_13_237_b4 Numeric.ok_13_237_b3
private theorem mean13_238 : core data13 dataPacked13 238 = true :=
  numericU238 Numeric.ok_13_238_a4 Numeric.ok_13_238_a3 Numeric.ok_13_238_b4 Numeric.ok_13_238_b3
private theorem mean13_239 : core data13 dataPacked13 239 = true :=
  numericU239 Numeric.ok_13_239_a4 Numeric.ok_13_239_a3 Numeric.ok_13_239_b4 Numeric.ok_13_239_b3

theorem spanE13V232 : Segment data13 dataPacked13 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean13_232)
  (single mean13_233))
  (join 234 1 1
  (single mean13_234)
  (single mean13_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean13_236)
  (single mean13_237))
  (join 238 1 1
  (single mean13_238)
  (single mean13_239))))

private theorem mean13_240 : core data13 dataPacked13 240 = true :=
  numericU240 Numeric.ok_13_240_a4 Numeric.ok_13_240_a3 Numeric.ok_13_240_b4 Numeric.ok_13_240_b3
private theorem mean13_241 : core data13 dataPacked13 241 = true :=
  numericU241 Numeric.ok_13_241_a4 Numeric.ok_13_241_a3 Numeric.ok_13_241_b4 Numeric.ok_13_241_b3
private theorem mean13_242 : core data13 dataPacked13 242 = true :=
  numericU242 Numeric.ok_13_242_a4 Numeric.ok_13_242_a3 Numeric.ok_13_242_b4 Numeric.ok_13_242_b3
private theorem mean13_243 : core data13 dataPacked13 243 = true :=
  numericU243 Numeric.ok_13_243_a4 Numeric.ok_13_243_a3 Numeric.ok_13_243_b4 Numeric.ok_13_243_b3
private theorem mean13_244 : core data13 dataPacked13 244 = true :=
  numericU244 Numeric.ok_13_244_a4 Numeric.ok_13_244_a3 Numeric.ok_13_244_b4 Numeric.ok_13_244_b3
private theorem mean13_245 : core data13 dataPacked13 245 = true :=
  numericU245 Numeric.ok_13_245_a4 Numeric.ok_13_245_a3 Numeric.ok_13_245_b4 Numeric.ok_13_245_b3
private theorem mean13_246 : core data13 dataPacked13 246 = true :=
  numericU246 Numeric.ok_13_246_a4 Numeric.ok_13_246_a3 Numeric.ok_13_246_b4 Numeric.ok_13_246_b3
private theorem mean13_247 : core data13 dataPacked13 247 = true :=
  numericU247 Numeric.ok_13_247_a4 Numeric.ok_13_247_a3 Numeric.ok_13_247_b4 Numeric.ok_13_247_b3

theorem spanE13V240 : Segment data13 dataPacked13 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean13_240)
  (single mean13_241))
  (join 242 1 1
  (single mean13_242)
  (single mean13_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean13_244)
  (single mean13_245))
  (join 246 1 1
  (single mean13_246)
  (single mean13_247))))

private theorem mean13_248 : core data13 dataPacked13 248 = true :=
  numericU248 Numeric.ok_13_248_a4 Numeric.ok_13_248_a3 Numeric.ok_13_248_b4 Numeric.ok_13_248_b3
private theorem mean13_249 : core data13 dataPacked13 249 = true :=
  numericU249 Numeric.ok_13_249_a4 Numeric.ok_13_249_a3 Numeric.ok_13_249_b4 Numeric.ok_13_249_b3
private theorem mean13_250 : core data13 dataPacked13 250 = true :=
  numericU250 Numeric.ok_13_250_a4 Numeric.ok_13_250_a3 Numeric.ok_13_250_b4 Numeric.ok_13_250_b3
private theorem mean13_251 : core data13 dataPacked13 251 = true :=
  numericU251 Numeric.ok_13_251_a4 Numeric.ok_13_251_a3 Numeric.ok_13_251_b4 Numeric.ok_13_251_b3
private theorem mean13_252 : core data13 dataPacked13 252 = true :=
  numericU252 Numeric.ok_13_252_a4 Numeric.ok_13_252_a3 Numeric.ok_13_252_b4 Numeric.ok_13_252_b3
private theorem mean13_253 : core data13 dataPacked13 253 = true :=
  numericU253 Numeric.ok_13_253_a4 Numeric.ok_13_253_a3 Numeric.ok_13_253_b4 Numeric.ok_13_253_b3
private theorem mean13_254 : core data13 dataPacked13 254 = true :=
  numericU254 Numeric.ok_13_254_a4 Numeric.ok_13_254_a3 Numeric.ok_13_254_b4 Numeric.ok_13_254_b3
private theorem mean13_255 : core data13 dataPacked13 255 = true :=
  numericU255 Numeric.ok_13_255_a4 Numeric.ok_13_255_a3 Numeric.ok_13_255_b4 Numeric.ok_13_255_b3

theorem spanE13V248 : Segment data13 dataPacked13 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean13_248)
  (single mean13_249))
  (join 250 1 1
  (single mean13_250)
  (single mean13_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean13_252)
  (single mean13_253))
  (join 254 1 1
  (single mean13_254)
  (single mean13_255))))

private theorem mean13_256 : core data13 dataPacked13 256 = true :=
  numericU256 Numeric.ok_13_256_a4 Numeric.ok_13_256_a3 Numeric.ok_13_256_b4 Numeric.ok_13_256_b3
private theorem mean13_257 : core data13 dataPacked13 257 = true :=
  numericU257 Numeric.ok_13_257_a4 Numeric.ok_13_257_a3 Numeric.ok_13_257_b4 Numeric.ok_13_257_b3
private theorem mean13_258 : core data13 dataPacked13 258 = true :=
  numericU258 Numeric.ok_13_258_a4 Numeric.ok_13_258_a3 Numeric.ok_13_258_b4 Numeric.ok_13_258_b3
private theorem mean13_259 : core data13 dataPacked13 259 = true :=
  numericU259 Numeric.ok_13_259_a4 Numeric.ok_13_259_a3 Numeric.ok_13_259_b4 Numeric.ok_13_259_b3
private theorem mean13_260 : core data13 dataPacked13 260 = true :=
  numericU260 Numeric.ok_13_260_a4 Numeric.ok_13_260_a3 Numeric.ok_13_260_b4 Numeric.ok_13_260_b3
private theorem mean13_261 : core data13 dataPacked13 261 = true :=
  numericU261 Numeric.ok_13_261_a4 Numeric.ok_13_261_a3 Numeric.ok_13_261_b4 Numeric.ok_13_261_b3
private theorem mean13_262 : core data13 dataPacked13 262 = true :=
  numericU262 Numeric.ok_13_262_a4 Numeric.ok_13_262_a3 Numeric.ok_13_262_b4 Numeric.ok_13_262_b3
private theorem mean13_263 : core data13 dataPacked13 263 = true :=
  numericU263 Numeric.ok_13_263_a4 Numeric.ok_13_263_a3 Numeric.ok_13_263_b4 Numeric.ok_13_263_b3

theorem spanE13V256 : Segment data13 dataPacked13 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean13_256)
  (single mean13_257))
  (join 258 1 1
  (single mean13_258)
  (single mean13_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean13_260)
  (single mean13_261))
  (join 262 1 1
  (single mean13_262)
  (single mean13_263))))


end Reservations.Exterior.CertKernel.Ultra
