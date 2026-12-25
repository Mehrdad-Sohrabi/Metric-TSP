import Reservations.UltraData02
import Reservations.TestU080
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E02V128
import Reservations.Numeric.E02V136
import Reservations.Numeric.E02V144
import Reservations.Numeric.E02V152
import Reservations.Numeric.E02V160
import Reservations.Numeric.E02V168
import Reservations.Numeric.E02V176
import Reservations.Numeric.E02V184
import Reservations.Numeric.E02V192
import Reservations.Numeric.E02V200
import Reservations.Numeric.E02V208
import Reservations.Numeric.E02V216
import Reservations.Numeric.E02V224
import Reservations.Numeric.E02V232
import Reservations.Numeric.E02V240
import Reservations.Numeric.E02V248
import Reservations.Numeric.E02V256
import Reservations.Numeric.E02V264

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean02_128 : core data02 dataPacked02 128 = true :=
  numericU128 Numeric.ok_02_128_a4 Numeric.ok_02_128_a3 Numeric.ok_02_128_a2 Numeric.ok_02_128_b4 Numeric.ok_02_128_b3 Numeric.ok_02_128_b2
private theorem mean02_129 : core data02 dataPacked02 129 = true :=
  numericU129 Numeric.ok_02_129_a4 Numeric.ok_02_129_a3 Numeric.ok_02_129_a2 Numeric.ok_02_129_b4 Numeric.ok_02_129_b3 Numeric.ok_02_129_b2
private theorem mean02_130 : core data02 dataPacked02 130 = true :=
  numericU130 Numeric.ok_02_130_a4 Numeric.ok_02_130_a3 Numeric.ok_02_130_a2 Numeric.ok_02_130_b4 Numeric.ok_02_130_b3 Numeric.ok_02_130_b2
private theorem mean02_131 : core data02 dataPacked02 131 = true :=
  numericU131 Numeric.ok_02_131_a4 Numeric.ok_02_131_a3 Numeric.ok_02_131_a2 Numeric.ok_02_131_b4 Numeric.ok_02_131_b3 Numeric.ok_02_131_b2
private theorem mean02_132 : core data02 dataPacked02 132 = true :=
  numericU132 Numeric.ok_02_132_a4 Numeric.ok_02_132_a3 Numeric.ok_02_132_a2 Numeric.ok_02_132_b4 Numeric.ok_02_132_b3 Numeric.ok_02_132_b2
private theorem mean02_133 : core data02 dataPacked02 133 = true :=
  numericU133 Numeric.ok_02_133_a4 Numeric.ok_02_133_a3 Numeric.ok_02_133_a2 Numeric.ok_02_133_b4 Numeric.ok_02_133_b3 Numeric.ok_02_133_b2
private theorem mean02_134 : core data02 dataPacked02 134 = true :=
  numericU134 Numeric.ok_02_134_a4 Numeric.ok_02_134_a3 Numeric.ok_02_134_a2 Numeric.ok_02_134_b4 Numeric.ok_02_134_b3 Numeric.ok_02_134_b2
private theorem mean02_135 : core data02 dataPacked02 135 = true :=
  numericU135 Numeric.ok_02_135_a4 Numeric.ok_02_135_a3 Numeric.ok_02_135_a2 Numeric.ok_02_135_b4 Numeric.ok_02_135_b3 Numeric.ok_02_135_b2

theorem spanE02V128 : Segment data02 dataPacked02 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean02_128)
  (single mean02_129))
  (join 130 1 1
  (single mean02_130)
  (single mean02_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean02_132)
  (single mean02_133))
  (join 134 1 1
  (single mean02_134)
  (single mean02_135))))

private theorem mean02_136 : core data02 dataPacked02 136 = true :=
  numericU136 Numeric.ok_02_136_a4 Numeric.ok_02_136_a3 Numeric.ok_02_136_a2 Numeric.ok_02_136_b4 Numeric.ok_02_136_b3 Numeric.ok_02_136_b2
private theorem mean02_137 : core data02 dataPacked02 137 = true :=
  numericU137 Numeric.ok_02_137_a4 Numeric.ok_02_137_a3 Numeric.ok_02_137_a2 Numeric.ok_02_137_b4 Numeric.ok_02_137_b3 Numeric.ok_02_137_b2
private theorem mean02_138 : core data02 dataPacked02 138 = true :=
  numericU138 Numeric.ok_02_138_a4 Numeric.ok_02_138_a3 Numeric.ok_02_138_a2 Numeric.ok_02_138_b4 Numeric.ok_02_138_b3 Numeric.ok_02_138_b2
private theorem mean02_139 : core data02 dataPacked02 139 = true :=
  numericU139 Numeric.ok_02_139_a4 Numeric.ok_02_139_a3 Numeric.ok_02_139_a2 Numeric.ok_02_139_b4 Numeric.ok_02_139_b3 Numeric.ok_02_139_b2
private theorem mean02_140 : core data02 dataPacked02 140 = true :=
  numericU140 Numeric.ok_02_140_a4 Numeric.ok_02_140_a3 Numeric.ok_02_140_a2 Numeric.ok_02_140_b4 Numeric.ok_02_140_b3 Numeric.ok_02_140_b2
private theorem mean02_141 : core data02 dataPacked02 141 = true :=
  numericU141 Numeric.ok_02_141_a4 Numeric.ok_02_141_a3 Numeric.ok_02_141_a2 Numeric.ok_02_141_b4 Numeric.ok_02_141_b3 Numeric.ok_02_141_b2
private theorem mean02_142 : core data02 dataPacked02 142 = true :=
  numericU142 Numeric.ok_02_142_a4 Numeric.ok_02_142_a3 Numeric.ok_02_142_a2 Numeric.ok_02_142_b4 Numeric.ok_02_142_b3 Numeric.ok_02_142_b2
private theorem mean02_143 : core data02 dataPacked02 143 = true :=
  numericU143 Numeric.ok_02_143_a4 Numeric.ok_02_143_a3 Numeric.ok_02_143_a2 Numeric.ok_02_143_b4 Numeric.ok_02_143_b3 Numeric.ok_02_143_b2

theorem spanE02V136 : Segment data02 dataPacked02 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean02_136)
  (single mean02_137))
  (join 138 1 1
  (single mean02_138)
  (single mean02_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean02_140)
  (single mean02_141))
  (join 142 1 1
  (single mean02_142)
  (single mean02_143))))

private theorem mean02_144 : core data02 dataPacked02 144 = true :=
  numericU144 Numeric.ok_02_144_a4 Numeric.ok_02_144_a3 Numeric.ok_02_144_a2 Numeric.ok_02_144_b4 Numeric.ok_02_144_b3 Numeric.ok_02_144_b2
private theorem mean02_145 : core data02 dataPacked02 145 = true :=
  numericU145 Numeric.ok_02_145_a4 Numeric.ok_02_145_a3 Numeric.ok_02_145_a2 Numeric.ok_02_145_b4 Numeric.ok_02_145_b3 Numeric.ok_02_145_b2
private theorem mean02_146 : core data02 dataPacked02 146 = true :=
  numericU146 Numeric.ok_02_146_a4 Numeric.ok_02_146_a3 Numeric.ok_02_146_a2 Numeric.ok_02_146_b4 Numeric.ok_02_146_b3 Numeric.ok_02_146_b2
private theorem mean02_147 : core data02 dataPacked02 147 = true :=
  numericU147 Numeric.ok_02_147_a4 Numeric.ok_02_147_a3 Numeric.ok_02_147_a2 Numeric.ok_02_147_b4 Numeric.ok_02_147_b3 Numeric.ok_02_147_b2
private theorem mean02_148 : core data02 dataPacked02 148 = true :=
  numericU148 Numeric.ok_02_148_a4 Numeric.ok_02_148_a3 Numeric.ok_02_148_a2 Numeric.ok_02_148_b4 Numeric.ok_02_148_b3 Numeric.ok_02_148_b2
private theorem mean02_149 : core data02 dataPacked02 149 = true :=
  numericU149 Numeric.ok_02_149_a4 Numeric.ok_02_149_a3 Numeric.ok_02_149_a2 Numeric.ok_02_149_b4 Numeric.ok_02_149_b3 Numeric.ok_02_149_b2
private theorem mean02_150 : core data02 dataPacked02 150 = true :=
  numericU150 Numeric.ok_02_150_a4 Numeric.ok_02_150_a3 Numeric.ok_02_150_a2 Numeric.ok_02_150_b4 Numeric.ok_02_150_b3 Numeric.ok_02_150_b2
private theorem mean02_151 : core data02 dataPacked02 151 = true :=
  numericU151 Numeric.ok_02_151_a4 Numeric.ok_02_151_a3 Numeric.ok_02_151_a2 Numeric.ok_02_151_b4 Numeric.ok_02_151_b3 Numeric.ok_02_151_b2

theorem spanE02V144 : Segment data02 dataPacked02 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean02_144)
  (single mean02_145))
  (join 146 1 1
  (single mean02_146)
  (single mean02_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean02_148)
  (single mean02_149))
  (join 150 1 1
  (single mean02_150)
  (single mean02_151))))

private theorem mean02_152 : core data02 dataPacked02 152 = true :=
  numericU152 Numeric.ok_02_152_a4 Numeric.ok_02_152_a3 Numeric.ok_02_152_a2 Numeric.ok_02_152_b4 Numeric.ok_02_152_b3 Numeric.ok_02_152_b2
private theorem mean02_153 : core data02 dataPacked02 153 = true :=
  numericU153 Numeric.ok_02_153_a4 Numeric.ok_02_153_a3 Numeric.ok_02_153_a2 Numeric.ok_02_153_b4 Numeric.ok_02_153_b3 Numeric.ok_02_153_b2
private theorem mean02_154 : core data02 dataPacked02 154 = true :=
  numericU154 Numeric.ok_02_154_a4 Numeric.ok_02_154_a3 Numeric.ok_02_154_a2 Numeric.ok_02_154_b4 Numeric.ok_02_154_b3 Numeric.ok_02_154_b2
private theorem mean02_155 : core data02 dataPacked02 155 = true :=
  numericU155 Numeric.ok_02_155_a4 Numeric.ok_02_155_a3 Numeric.ok_02_155_a2 Numeric.ok_02_155_b4 Numeric.ok_02_155_b3 Numeric.ok_02_155_b2
private theorem mean02_156 : core data02 dataPacked02 156 = true :=
  numericU156 Numeric.ok_02_156_a4 Numeric.ok_02_156_a3 Numeric.ok_02_156_a2 Numeric.ok_02_156_b4 Numeric.ok_02_156_b3 Numeric.ok_02_156_b2
private theorem mean02_157 : core data02 dataPacked02 157 = true :=
  numericU157 Numeric.ok_02_157_a4 Numeric.ok_02_157_a3 Numeric.ok_02_157_a2 Numeric.ok_02_157_b4 Numeric.ok_02_157_b3 Numeric.ok_02_157_b2
private theorem mean02_158 : core data02 dataPacked02 158 = true :=
  numericU158 Numeric.ok_02_158_a4 Numeric.ok_02_158_a3 Numeric.ok_02_158_a2 Numeric.ok_02_158_b4 Numeric.ok_02_158_b3 Numeric.ok_02_158_b2
private theorem mean02_159 : core data02 dataPacked02 159 = true :=
  numericU159 Numeric.ok_02_159_a4 Numeric.ok_02_159_a3 Numeric.ok_02_159_a2 Numeric.ok_02_159_b4 Numeric.ok_02_159_b3 Numeric.ok_02_159_b2

theorem spanE02V152 : Segment data02 dataPacked02 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean02_152)
  (single mean02_153))
  (join 154 1 1
  (single mean02_154)
  (single mean02_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean02_156)
  (single mean02_157))
  (join 158 1 1
  (single mean02_158)
  (single mean02_159))))

private theorem mean02_160 : core data02 dataPacked02 160 = true :=
  numericU160 Numeric.ok_02_160_a4 Numeric.ok_02_160_a3 Numeric.ok_02_160_a2 Numeric.ok_02_160_b4 Numeric.ok_02_160_b3 Numeric.ok_02_160_b2
private theorem mean02_161 : core data02 dataPacked02 161 = true :=
  numericU161 Numeric.ok_02_161_a4 Numeric.ok_02_161_a3 Numeric.ok_02_161_a2 Numeric.ok_02_161_b4 Numeric.ok_02_161_b3 Numeric.ok_02_161_b2
private theorem mean02_162 : core data02 dataPacked02 162 = true :=
  numericU162 Numeric.ok_02_162_a4 Numeric.ok_02_162_a3 Numeric.ok_02_162_a2 Numeric.ok_02_162_b4 Numeric.ok_02_162_b3 Numeric.ok_02_162_b2
private theorem mean02_163 : core data02 dataPacked02 163 = true :=
  numericU163 Numeric.ok_02_163_a4 Numeric.ok_02_163_a3 Numeric.ok_02_163_a2 Numeric.ok_02_163_b4 Numeric.ok_02_163_b3 Numeric.ok_02_163_b2
private theorem mean02_164 : core data02 dataPacked02 164 = true :=
  numericU164 Numeric.ok_02_164_a4 Numeric.ok_02_164_a3 Numeric.ok_02_164_a2 Numeric.ok_02_164_b4 Numeric.ok_02_164_b3 Numeric.ok_02_164_b2
private theorem mean02_165 : core data02 dataPacked02 165 = true :=
  numericU165 Numeric.ok_02_165_a4 Numeric.ok_02_165_a3 Numeric.ok_02_165_a2 Numeric.ok_02_165_b4 Numeric.ok_02_165_b3 Numeric.ok_02_165_b2
private theorem mean02_166 : core data02 dataPacked02 166 = true :=
  numericU166 Numeric.ok_02_166_a4 Numeric.ok_02_166_a3 Numeric.ok_02_166_a2 Numeric.ok_02_166_b4 Numeric.ok_02_166_b3 Numeric.ok_02_166_b2
private theorem mean02_167 : core data02 dataPacked02 167 = true :=
  numericU167 Numeric.ok_02_167_a4 Numeric.ok_02_167_a3 Numeric.ok_02_167_a2 Numeric.ok_02_167_b4 Numeric.ok_02_167_b3 Numeric.ok_02_167_b2

theorem spanE02V160 : Segment data02 dataPacked02 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean02_160)
  (single mean02_161))
  (join 162 1 1
  (single mean02_162)
  (single mean02_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean02_164)
  (single mean02_165))
  (join 166 1 1
  (single mean02_166)
  (single mean02_167))))

private theorem mean02_168 : core data02 dataPacked02 168 = true :=
  numericU168 Numeric.ok_02_168_a4 Numeric.ok_02_168_a3 Numeric.ok_02_168_a2 Numeric.ok_02_168_b4 Numeric.ok_02_168_b3 Numeric.ok_02_168_b2
private theorem mean02_169 : core data02 dataPacked02 169 = true :=
  numericU169 Numeric.ok_02_169_a4 Numeric.ok_02_169_a3 Numeric.ok_02_169_a2 Numeric.ok_02_169_b4 Numeric.ok_02_169_b3 Numeric.ok_02_169_b2
private theorem mean02_170 : core data02 dataPacked02 170 = true :=
  numericU170 Numeric.ok_02_170_a4 Numeric.ok_02_170_a3 Numeric.ok_02_170_a2 Numeric.ok_02_170_b4 Numeric.ok_02_170_b3 Numeric.ok_02_170_b2
private theorem mean02_171 : core data02 dataPacked02 171 = true :=
  numericU171 Numeric.ok_02_171_a4 Numeric.ok_02_171_a3 Numeric.ok_02_171_a2 Numeric.ok_02_171_b4 Numeric.ok_02_171_b3 Numeric.ok_02_171_b2
private theorem mean02_172 : core data02 dataPacked02 172 = true :=
  numericU172 Numeric.ok_02_172_a4 Numeric.ok_02_172_a3 Numeric.ok_02_172_a2 Numeric.ok_02_172_b4 Numeric.ok_02_172_b3 Numeric.ok_02_172_b2
private theorem mean02_173 : core data02 dataPacked02 173 = true :=
  numericU173 Numeric.ok_02_173_a4 Numeric.ok_02_173_a3 Numeric.ok_02_173_a2 Numeric.ok_02_173_b4 Numeric.ok_02_173_b3 Numeric.ok_02_173_b2
private theorem mean02_174 : core data02 dataPacked02 174 = true :=
  numericU174 Numeric.ok_02_174_a4 Numeric.ok_02_174_a3 Numeric.ok_02_174_a2 Numeric.ok_02_174_b4 Numeric.ok_02_174_b3 Numeric.ok_02_174_b2
private theorem mean02_175 : core data02 dataPacked02 175 = true :=
  numericU175 Numeric.ok_02_175_a4 Numeric.ok_02_175_a3 Numeric.ok_02_175_a2 Numeric.ok_02_175_b4 Numeric.ok_02_175_b3 Numeric.ok_02_175_b2

theorem spanE02V168 : Segment data02 dataPacked02 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean02_168)
  (single mean02_169))
  (join 170 1 1
  (single mean02_170)
  (single mean02_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean02_172)
  (single mean02_173))
  (join 174 1 1
  (single mean02_174)
  (single mean02_175))))

private theorem mean02_176 : core data02 dataPacked02 176 = true :=
  numericU176 Numeric.ok_02_176_a4 Numeric.ok_02_176_a3 Numeric.ok_02_176_a2 Numeric.ok_02_176_b4 Numeric.ok_02_176_b3 Numeric.ok_02_176_b2
private theorem mean02_177 : core data02 dataPacked02 177 = true :=
  numericU177 Numeric.ok_02_177_a4 Numeric.ok_02_177_a3 Numeric.ok_02_177_a2 Numeric.ok_02_177_b4 Numeric.ok_02_177_b3 Numeric.ok_02_177_b2
private theorem mean02_178 : core data02 dataPacked02 178 = true :=
  numericU178 Numeric.ok_02_178_a4 Numeric.ok_02_178_a3 Numeric.ok_02_178_a2 Numeric.ok_02_178_b4 Numeric.ok_02_178_b3 Numeric.ok_02_178_b2
private theorem mean02_179 : core data02 dataPacked02 179 = true :=
  numericU179 Numeric.ok_02_179_a4 Numeric.ok_02_179_a3 Numeric.ok_02_179_a2 Numeric.ok_02_179_b4 Numeric.ok_02_179_b3 Numeric.ok_02_179_b2
private theorem mean02_180 : core data02 dataPacked02 180 = true :=
  numericU180 Numeric.ok_02_180_a4 Numeric.ok_02_180_a3 Numeric.ok_02_180_a2 Numeric.ok_02_180_b4 Numeric.ok_02_180_b3 Numeric.ok_02_180_b2
private theorem mean02_181 : core data02 dataPacked02 181 = true :=
  numericU181 Numeric.ok_02_181_a4 Numeric.ok_02_181_a3 Numeric.ok_02_181_a2 Numeric.ok_02_181_b4 Numeric.ok_02_181_b3 Numeric.ok_02_181_b2
private theorem mean02_182 : core data02 dataPacked02 182 = true :=
  numericU182 Numeric.ok_02_182_a4 Numeric.ok_02_182_a3 Numeric.ok_02_182_a2 Numeric.ok_02_182_b4 Numeric.ok_02_182_b3 Numeric.ok_02_182_b2
private theorem mean02_183 : core data02 dataPacked02 183 = true :=
  numericU183 Numeric.ok_02_183_a4 Numeric.ok_02_183_a3 Numeric.ok_02_183_a2 Numeric.ok_02_183_b4 Numeric.ok_02_183_b3 Numeric.ok_02_183_b2

theorem spanE02V176 : Segment data02 dataPacked02 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean02_176)
  (single mean02_177))
  (join 178 1 1
  (single mean02_178)
  (single mean02_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean02_180)
  (single mean02_181))
  (join 182 1 1
  (single mean02_182)
  (single mean02_183))))

private theorem mean02_184 : core data02 dataPacked02 184 = true :=
  numericU184 Numeric.ok_02_184_a4 Numeric.ok_02_184_a3 Numeric.ok_02_184_a2 Numeric.ok_02_184_b4 Numeric.ok_02_184_b3 Numeric.ok_02_184_b2
private theorem mean02_185 : core data02 dataPacked02 185 = true :=
  numericU185 Numeric.ok_02_185_a4 Numeric.ok_02_185_a3 Numeric.ok_02_185_a2 Numeric.ok_02_185_b4 Numeric.ok_02_185_b3 Numeric.ok_02_185_b2
private theorem mean02_186 : core data02 dataPacked02 186 = true :=
  numericU186 Numeric.ok_02_186_a4 Numeric.ok_02_186_a3 Numeric.ok_02_186_a2 Numeric.ok_02_186_b4 Numeric.ok_02_186_b3 Numeric.ok_02_186_b2
private theorem mean02_187 : core data02 dataPacked02 187 = true :=
  numericU187 Numeric.ok_02_187_a4 Numeric.ok_02_187_a3 Numeric.ok_02_187_a2 Numeric.ok_02_187_b4 Numeric.ok_02_187_b3 Numeric.ok_02_187_b2
private theorem mean02_188 : core data02 dataPacked02 188 = true :=
  numericU188 Numeric.ok_02_188_a4 Numeric.ok_02_188_a3 Numeric.ok_02_188_a2 Numeric.ok_02_188_b4 Numeric.ok_02_188_b3 Numeric.ok_02_188_b2
private theorem mean02_189 : core data02 dataPacked02 189 = true :=
  numericU189 Numeric.ok_02_189_a4 Numeric.ok_02_189_a3 Numeric.ok_02_189_a2 Numeric.ok_02_189_b4 Numeric.ok_02_189_b3 Numeric.ok_02_189_b2
private theorem mean02_190 : core data02 dataPacked02 190 = true :=
  numericU190 Numeric.ok_02_190_a4 Numeric.ok_02_190_a3 Numeric.ok_02_190_a2 Numeric.ok_02_190_b4 Numeric.ok_02_190_b3 Numeric.ok_02_190_b2
private theorem mean02_191 : core data02 dataPacked02 191 = true :=
  numericU191 Numeric.ok_02_191_a4 Numeric.ok_02_191_a3 Numeric.ok_02_191_a2 Numeric.ok_02_191_b4 Numeric.ok_02_191_b3 Numeric.ok_02_191_b2

theorem spanE02V184 : Segment data02 dataPacked02 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean02_184)
  (single mean02_185))
  (join 186 1 1
  (single mean02_186)
  (single mean02_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean02_188)
  (single mean02_189))
  (join 190 1 1
  (single mean02_190)
  (single mean02_191))))

private theorem mean02_192 : core data02 dataPacked02 192 = true :=
  numericU192 Numeric.ok_02_192_a4 Numeric.ok_02_192_a3 Numeric.ok_02_192_a2 Numeric.ok_02_192_b4 Numeric.ok_02_192_b3 Numeric.ok_02_192_b2
private theorem mean02_193 : core data02 dataPacked02 193 = true :=
  numericU193 Numeric.ok_02_193_a4 Numeric.ok_02_193_a3 Numeric.ok_02_193_a2 Numeric.ok_02_193_b4 Numeric.ok_02_193_b3 Numeric.ok_02_193_b2
private theorem mean02_194 : core data02 dataPacked02 194 = true :=
  numericU194 Numeric.ok_02_194_a4 Numeric.ok_02_194_a3 Numeric.ok_02_194_a2 Numeric.ok_02_194_b4 Numeric.ok_02_194_b3 Numeric.ok_02_194_b2
private theorem mean02_195 : core data02 dataPacked02 195 = true :=
  numericU195 Numeric.ok_02_195_a4 Numeric.ok_02_195_a3 Numeric.ok_02_195_a2 Numeric.ok_02_195_b4 Numeric.ok_02_195_b3 Numeric.ok_02_195_b2
private theorem mean02_196 : core data02 dataPacked02 196 = true :=
  numericU196 Numeric.ok_02_196_a4 Numeric.ok_02_196_a3 Numeric.ok_02_196_a2 Numeric.ok_02_196_b4 Numeric.ok_02_196_b3 Numeric.ok_02_196_b2
private theorem mean02_197 : core data02 dataPacked02 197 = true :=
  numericU197 Numeric.ok_02_197_a4 Numeric.ok_02_197_a3 Numeric.ok_02_197_a2 Numeric.ok_02_197_b4 Numeric.ok_02_197_b3 Numeric.ok_02_197_b2
private theorem mean02_198 : core data02 dataPacked02 198 = true :=
  numericU198 Numeric.ok_02_198_a4 Numeric.ok_02_198_a3 Numeric.ok_02_198_a2 Numeric.ok_02_198_b4 Numeric.ok_02_198_b3 Numeric.ok_02_198_b2
private theorem mean02_199 : core data02 dataPacked02 199 = true :=
  numericU199 Numeric.ok_02_199_a4 Numeric.ok_02_199_a3 Numeric.ok_02_199_a2 Numeric.ok_02_199_b4 Numeric.ok_02_199_b3 Numeric.ok_02_199_b2

theorem spanE02V192 : Segment data02 dataPacked02 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean02_192)
  (single mean02_193))
  (join 194 1 1
  (single mean02_194)
  (single mean02_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean02_196)
  (single mean02_197))
  (join 198 1 1
  (single mean02_198)
  (single mean02_199))))

private theorem mean02_200 : core data02 dataPacked02 200 = true :=
  numericU200 Numeric.ok_02_200_a4 Numeric.ok_02_200_a3 Numeric.ok_02_200_b4 Numeric.ok_02_200_b3
private theorem mean02_201 : core data02 dataPacked02 201 = true :=
  numericU201 Numeric.ok_02_201_a4 Numeric.ok_02_201_a3 Numeric.ok_02_201_b4 Numeric.ok_02_201_b3
private theorem mean02_202 : core data02 dataPacked02 202 = true :=
  numericU202 Numeric.ok_02_202_a4 Numeric.ok_02_202_a3 Numeric.ok_02_202_b4 Numeric.ok_02_202_b3
private theorem mean02_203 : core data02 dataPacked02 203 = true :=
  numericU203 Numeric.ok_02_203_a4 Numeric.ok_02_203_a3 Numeric.ok_02_203_b4 Numeric.ok_02_203_b3
private theorem mean02_204 : core data02 dataPacked02 204 = true :=
  numericU204 Numeric.ok_02_204_a4 Numeric.ok_02_204_a3 Numeric.ok_02_204_b4 Numeric.ok_02_204_b3
private theorem mean02_205 : core data02 dataPacked02 205 = true :=
  numericU205 Numeric.ok_02_205_a4 Numeric.ok_02_205_a3 Numeric.ok_02_205_b4 Numeric.ok_02_205_b3
private theorem mean02_206 : core data02 dataPacked02 206 = true :=
  numericU206 Numeric.ok_02_206_a4 Numeric.ok_02_206_a3 Numeric.ok_02_206_b4 Numeric.ok_02_206_b3
private theorem mean02_207 : core data02 dataPacked02 207 = true :=
  numericU207 Numeric.ok_02_207_a4 Numeric.ok_02_207_a3 Numeric.ok_02_207_b4 Numeric.ok_02_207_b3

theorem spanE02V200 : Segment data02 dataPacked02 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean02_200)
  (single mean02_201))
  (join 202 1 1
  (single mean02_202)
  (single mean02_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean02_204)
  (single mean02_205))
  (join 206 1 1
  (single mean02_206)
  (single mean02_207))))

private theorem mean02_208 : core data02 dataPacked02 208 = true :=
  numericU208 Numeric.ok_02_208_a4 Numeric.ok_02_208_a3 Numeric.ok_02_208_b4 Numeric.ok_02_208_b3
private theorem mean02_209 : core data02 dataPacked02 209 = true :=
  numericU209 Numeric.ok_02_209_a4 Numeric.ok_02_209_a3 Numeric.ok_02_209_b4 Numeric.ok_02_209_b3
private theorem mean02_210 : core data02 dataPacked02 210 = true :=
  numericU210 Numeric.ok_02_210_a4 Numeric.ok_02_210_a3 Numeric.ok_02_210_b4 Numeric.ok_02_210_b3
private theorem mean02_211 : core data02 dataPacked02 211 = true :=
  numericU211 Numeric.ok_02_211_a4 Numeric.ok_02_211_a3 Numeric.ok_02_211_b4 Numeric.ok_02_211_b3
private theorem mean02_212 : core data02 dataPacked02 212 = true :=
  numericU212 Numeric.ok_02_212_a4 Numeric.ok_02_212_a3 Numeric.ok_02_212_b4 Numeric.ok_02_212_b3
private theorem mean02_213 : core data02 dataPacked02 213 = true :=
  numericU213 Numeric.ok_02_213_a4 Numeric.ok_02_213_a3 Numeric.ok_02_213_b4 Numeric.ok_02_213_b3
private theorem mean02_214 : core data02 dataPacked02 214 = true :=
  numericU214 Numeric.ok_02_214_a4 Numeric.ok_02_214_a3 Numeric.ok_02_214_b4 Numeric.ok_02_214_b3
private theorem mean02_215 : core data02 dataPacked02 215 = true :=
  numericU215 Numeric.ok_02_215_a4 Numeric.ok_02_215_a3 Numeric.ok_02_215_b4 Numeric.ok_02_215_b3

theorem spanE02V208 : Segment data02 dataPacked02 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean02_208)
  (single mean02_209))
  (join 210 1 1
  (single mean02_210)
  (single mean02_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean02_212)
  (single mean02_213))
  (join 214 1 1
  (single mean02_214)
  (single mean02_215))))

private theorem mean02_216 : core data02 dataPacked02 216 = true :=
  numericU216 Numeric.ok_02_216_a4 Numeric.ok_02_216_a3 Numeric.ok_02_216_b4 Numeric.ok_02_216_b3
private theorem mean02_217 : core data02 dataPacked02 217 = true :=
  numericU217 Numeric.ok_02_217_a4 Numeric.ok_02_217_a3 Numeric.ok_02_217_b4 Numeric.ok_02_217_b3
private theorem mean02_218 : core data02 dataPacked02 218 = true :=
  numericU218 Numeric.ok_02_218_a4 Numeric.ok_02_218_a3 Numeric.ok_02_218_b4 Numeric.ok_02_218_b3
private theorem mean02_219 : core data02 dataPacked02 219 = true :=
  numericU219 Numeric.ok_02_219_a4 Numeric.ok_02_219_a3 Numeric.ok_02_219_b4 Numeric.ok_02_219_b3
private theorem mean02_220 : core data02 dataPacked02 220 = true :=
  numericU220 Numeric.ok_02_220_a4 Numeric.ok_02_220_a3 Numeric.ok_02_220_b4 Numeric.ok_02_220_b3
private theorem mean02_221 : core data02 dataPacked02 221 = true :=
  numericU221 Numeric.ok_02_221_a4 Numeric.ok_02_221_a3 Numeric.ok_02_221_b4 Numeric.ok_02_221_b3
private theorem mean02_222 : core data02 dataPacked02 222 = true :=
  numericU222 Numeric.ok_02_222_a4 Numeric.ok_02_222_a3 Numeric.ok_02_222_b4 Numeric.ok_02_222_b3
private theorem mean02_223 : core data02 dataPacked02 223 = true :=
  numericU223 Numeric.ok_02_223_a4 Numeric.ok_02_223_a3 Numeric.ok_02_223_b4 Numeric.ok_02_223_b3

theorem spanE02V216 : Segment data02 dataPacked02 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean02_216)
  (single mean02_217))
  (join 218 1 1
  (single mean02_218)
  (single mean02_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean02_220)
  (single mean02_221))
  (join 222 1 1
  (single mean02_222)
  (single mean02_223))))

private theorem mean02_224 : core data02 dataPacked02 224 = true :=
  numericU224 Numeric.ok_02_224_a4 Numeric.ok_02_224_a3 Numeric.ok_02_224_b4 Numeric.ok_02_224_b3
private theorem mean02_225 : core data02 dataPacked02 225 = true :=
  numericU225 Numeric.ok_02_225_a4 Numeric.ok_02_225_a3 Numeric.ok_02_225_b4 Numeric.ok_02_225_b3
private theorem mean02_226 : core data02 dataPacked02 226 = true :=
  numericU226 Numeric.ok_02_226_a4 Numeric.ok_02_226_a3 Numeric.ok_02_226_b4 Numeric.ok_02_226_b3
private theorem mean02_227 : core data02 dataPacked02 227 = true :=
  numericU227 Numeric.ok_02_227_a4 Numeric.ok_02_227_a3 Numeric.ok_02_227_b4 Numeric.ok_02_227_b3
private theorem mean02_228 : core data02 dataPacked02 228 = true :=
  numericU228 Numeric.ok_02_228_a4 Numeric.ok_02_228_a3 Numeric.ok_02_228_b4 Numeric.ok_02_228_b3
private theorem mean02_229 : core data02 dataPacked02 229 = true :=
  numericU229 Numeric.ok_02_229_a4 Numeric.ok_02_229_a3 Numeric.ok_02_229_b4 Numeric.ok_02_229_b3
private theorem mean02_230 : core data02 dataPacked02 230 = true :=
  numericU230 Numeric.ok_02_230_a4 Numeric.ok_02_230_a3 Numeric.ok_02_230_b4 Numeric.ok_02_230_b3
private theorem mean02_231 : core data02 dataPacked02 231 = true :=
  numericU231 Numeric.ok_02_231_a4 Numeric.ok_02_231_a3 Numeric.ok_02_231_b4 Numeric.ok_02_231_b3

theorem spanE02V224 : Segment data02 dataPacked02 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean02_224)
  (single mean02_225))
  (join 226 1 1
  (single mean02_226)
  (single mean02_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean02_228)
  (single mean02_229))
  (join 230 1 1
  (single mean02_230)
  (single mean02_231))))

private theorem mean02_232 : core data02 dataPacked02 232 = true :=
  numericU232 Numeric.ok_02_232_a4 Numeric.ok_02_232_a3 Numeric.ok_02_232_b4 Numeric.ok_02_232_b3
private theorem mean02_233 : core data02 dataPacked02 233 = true :=
  numericU233 Numeric.ok_02_233_a4 Numeric.ok_02_233_a3 Numeric.ok_02_233_b4 Numeric.ok_02_233_b3
private theorem mean02_234 : core data02 dataPacked02 234 = true :=
  numericU234 Numeric.ok_02_234_a4 Numeric.ok_02_234_a3 Numeric.ok_02_234_b4 Numeric.ok_02_234_b3
private theorem mean02_235 : core data02 dataPacked02 235 = true :=
  numericU235 Numeric.ok_02_235_a4 Numeric.ok_02_235_a3 Numeric.ok_02_235_b4 Numeric.ok_02_235_b3
private theorem mean02_236 : core data02 dataPacked02 236 = true :=
  numericU236 Numeric.ok_02_236_a4 Numeric.ok_02_236_a3 Numeric.ok_02_236_b4 Numeric.ok_02_236_b3
private theorem mean02_237 : core data02 dataPacked02 237 = true :=
  numericU237 Numeric.ok_02_237_a4 Numeric.ok_02_237_a3 Numeric.ok_02_237_b4 Numeric.ok_02_237_b3
private theorem mean02_238 : core data02 dataPacked02 238 = true :=
  numericU238 Numeric.ok_02_238_a4 Numeric.ok_02_238_a3 Numeric.ok_02_238_b4 Numeric.ok_02_238_b3
private theorem mean02_239 : core data02 dataPacked02 239 = true :=
  numericU239 Numeric.ok_02_239_a4 Numeric.ok_02_239_a3 Numeric.ok_02_239_b4 Numeric.ok_02_239_b3

theorem spanE02V232 : Segment data02 dataPacked02 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean02_232)
  (single mean02_233))
  (join 234 1 1
  (single mean02_234)
  (single mean02_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean02_236)
  (single mean02_237))
  (join 238 1 1
  (single mean02_238)
  (single mean02_239))))

private theorem mean02_240 : core data02 dataPacked02 240 = true :=
  numericU240 Numeric.ok_02_240_a4 Numeric.ok_02_240_a3 Numeric.ok_02_240_b4 Numeric.ok_02_240_b3
private theorem mean02_241 : core data02 dataPacked02 241 = true :=
  numericU241 Numeric.ok_02_241_a4 Numeric.ok_02_241_a3 Numeric.ok_02_241_b4 Numeric.ok_02_241_b3
private theorem mean02_242 : core data02 dataPacked02 242 = true :=
  numericU242 Numeric.ok_02_242_a4 Numeric.ok_02_242_a3 Numeric.ok_02_242_b4 Numeric.ok_02_242_b3
private theorem mean02_243 : core data02 dataPacked02 243 = true :=
  numericU243 Numeric.ok_02_243_a4 Numeric.ok_02_243_a3 Numeric.ok_02_243_b4 Numeric.ok_02_243_b3
private theorem mean02_244 : core data02 dataPacked02 244 = true :=
  numericU244 Numeric.ok_02_244_a4 Numeric.ok_02_244_a3 Numeric.ok_02_244_b4 Numeric.ok_02_244_b3
private theorem mean02_245 : core data02 dataPacked02 245 = true :=
  numericU245 Numeric.ok_02_245_a4 Numeric.ok_02_245_a3 Numeric.ok_02_245_b4 Numeric.ok_02_245_b3
private theorem mean02_246 : core data02 dataPacked02 246 = true :=
  numericU246 Numeric.ok_02_246_a4 Numeric.ok_02_246_a3 Numeric.ok_02_246_b4 Numeric.ok_02_246_b3
private theorem mean02_247 : core data02 dataPacked02 247 = true :=
  numericU247 Numeric.ok_02_247_a4 Numeric.ok_02_247_a3 Numeric.ok_02_247_b4 Numeric.ok_02_247_b3

theorem spanE02V240 : Segment data02 dataPacked02 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean02_240)
  (single mean02_241))
  (join 242 1 1
  (single mean02_242)
  (single mean02_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean02_244)
  (single mean02_245))
  (join 246 1 1
  (single mean02_246)
  (single mean02_247))))

private theorem mean02_248 : core data02 dataPacked02 248 = true :=
  numericU248 Numeric.ok_02_248_a4 Numeric.ok_02_248_a3 Numeric.ok_02_248_b4 Numeric.ok_02_248_b3
private theorem mean02_249 : core data02 dataPacked02 249 = true :=
  numericU249 Numeric.ok_02_249_a4 Numeric.ok_02_249_a3 Numeric.ok_02_249_b4 Numeric.ok_02_249_b3
private theorem mean02_250 : core data02 dataPacked02 250 = true :=
  numericU250 Numeric.ok_02_250_a4 Numeric.ok_02_250_a3 Numeric.ok_02_250_b4 Numeric.ok_02_250_b3
private theorem mean02_251 : core data02 dataPacked02 251 = true :=
  numericU251 Numeric.ok_02_251_a4 Numeric.ok_02_251_a3 Numeric.ok_02_251_b4 Numeric.ok_02_251_b3
private theorem mean02_252 : core data02 dataPacked02 252 = true :=
  numericU252 Numeric.ok_02_252_a4 Numeric.ok_02_252_a3 Numeric.ok_02_252_b4 Numeric.ok_02_252_b3
private theorem mean02_253 : core data02 dataPacked02 253 = true :=
  numericU253 Numeric.ok_02_253_a4 Numeric.ok_02_253_a3 Numeric.ok_02_253_b4 Numeric.ok_02_253_b3
private theorem mean02_254 : core data02 dataPacked02 254 = true :=
  numericU254 Numeric.ok_02_254_a4 Numeric.ok_02_254_a3 Numeric.ok_02_254_b4 Numeric.ok_02_254_b3
private theorem mean02_255 : core data02 dataPacked02 255 = true :=
  numericU255 Numeric.ok_02_255_a4 Numeric.ok_02_255_a3 Numeric.ok_02_255_b4 Numeric.ok_02_255_b3

theorem spanE02V248 : Segment data02 dataPacked02 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean02_248)
  (single mean02_249))
  (join 250 1 1
  (single mean02_250)
  (single mean02_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean02_252)
  (single mean02_253))
  (join 254 1 1
  (single mean02_254)
  (single mean02_255))))

private theorem mean02_256 : core data02 dataPacked02 256 = true :=
  numericU256 Numeric.ok_02_256_a4 Numeric.ok_02_256_a3 Numeric.ok_02_256_b4 Numeric.ok_02_256_b3
private theorem mean02_257 : core data02 dataPacked02 257 = true :=
  numericU257 Numeric.ok_02_257_a4 Numeric.ok_02_257_a3 Numeric.ok_02_257_b4 Numeric.ok_02_257_b3
private theorem mean02_258 : core data02 dataPacked02 258 = true :=
  numericU258 Numeric.ok_02_258_a4 Numeric.ok_02_258_a3 Numeric.ok_02_258_b4 Numeric.ok_02_258_b3
private theorem mean02_259 : core data02 dataPacked02 259 = true :=
  numericU259 Numeric.ok_02_259_a4 Numeric.ok_02_259_a3 Numeric.ok_02_259_b4 Numeric.ok_02_259_b3
private theorem mean02_260 : core data02 dataPacked02 260 = true :=
  numericU260 Numeric.ok_02_260_a4 Numeric.ok_02_260_a3 Numeric.ok_02_260_b4 Numeric.ok_02_260_b3
private theorem mean02_261 : core data02 dataPacked02 261 = true :=
  numericU261 Numeric.ok_02_261_a4 Numeric.ok_02_261_a3 Numeric.ok_02_261_b4 Numeric.ok_02_261_b3
private theorem mean02_262 : core data02 dataPacked02 262 = true :=
  numericU262 Numeric.ok_02_262_a4 Numeric.ok_02_262_a3 Numeric.ok_02_262_b4 Numeric.ok_02_262_b3
private theorem mean02_263 : core data02 dataPacked02 263 = true :=
  numericU263 Numeric.ok_02_263_a4 Numeric.ok_02_263_a3 Numeric.ok_02_263_b4 Numeric.ok_02_263_b3

theorem spanE02V256 : Segment data02 dataPacked02 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean02_256)
  (single mean02_257))
  (join 258 1 1
  (single mean02_258)
  (single mean02_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean02_260)
  (single mean02_261))
  (join 262 1 1
  (single mean02_262)
  (single mean02_263))))

private theorem mean02_264 : core data02 dataPacked02 264 = true :=
  numericU264 Numeric.ok_02_264_a4 Numeric.ok_02_264_a3 Numeric.ok_02_264_b4 Numeric.ok_02_264_b3
private theorem mean02_265 : core data02 dataPacked02 265 = true :=
  numericU265 Numeric.ok_02_265_a4 Numeric.ok_02_265_a3 Numeric.ok_02_265_b4 Numeric.ok_02_265_b3
private theorem mean02_266 : core data02 dataPacked02 266 = true :=
  numericU266 Numeric.ok_02_266_a4 Numeric.ok_02_266_a3 Numeric.ok_02_266_b4 Numeric.ok_02_266_b3
private theorem mean02_267 : core data02 dataPacked02 267 = true :=
  numericU267 Numeric.ok_02_267_a4 Numeric.ok_02_267_a3 Numeric.ok_02_267_b4 Numeric.ok_02_267_b3
private theorem mean02_268 : core data02 dataPacked02 268 = true :=
  numericU268 Numeric.ok_02_268_a4 Numeric.ok_02_268_a3 Numeric.ok_02_268_b4 Numeric.ok_02_268_b3
private theorem mean02_269 : core data02 dataPacked02 269 = true :=
  numericU269 Numeric.ok_02_269_a4 Numeric.ok_02_269_a3 Numeric.ok_02_269_b4 Numeric.ok_02_269_b3
private theorem mean02_270 : core data02 dataPacked02 270 = true :=
  numericU270 Numeric.ok_02_270_a4 Numeric.ok_02_270_a3 Numeric.ok_02_270_b4 Numeric.ok_02_270_b3
private theorem mean02_271 : core data02 dataPacked02 271 = true :=
  numericU271 Numeric.ok_02_271_a4 Numeric.ok_02_271_a3 Numeric.ok_02_271_b4 Numeric.ok_02_271_b3

theorem spanE02V264 : Segment data02 dataPacked02 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean02_264)
  (single mean02_265))
  (join 266 1 1
  (single mean02_266)
  (single mean02_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean02_268)
  (single mean02_269))
  (join 270 1 1
  (single mean02_270)
  (single mean02_271))))


end Reservations.Exterior.CertKernel.Ultra
