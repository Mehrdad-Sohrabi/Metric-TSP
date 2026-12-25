import Reservations.UltraData01
import Reservations.TestU080
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E01V128
import Reservations.Numeric.E01V136
import Reservations.Numeric.E01V144
import Reservations.Numeric.E01V152
import Reservations.Numeric.E01V160
import Reservations.Numeric.E01V168
import Reservations.Numeric.E01V176
import Reservations.Numeric.E01V184
import Reservations.Numeric.E01V192
import Reservations.Numeric.E01V200
import Reservations.Numeric.E01V208
import Reservations.Numeric.E01V216
import Reservations.Numeric.E01V224
import Reservations.Numeric.E01V232
import Reservations.Numeric.E01V240
import Reservations.Numeric.E01V248

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean01_128 : core data01 dataPacked01 128 = true :=
  numericU128 Numeric.ok_01_128_a4 Numeric.ok_01_128_a3 Numeric.ok_01_128_a2 Numeric.ok_01_128_b4 Numeric.ok_01_128_b3 Numeric.ok_01_128_b2
private theorem mean01_129 : core data01 dataPacked01 129 = true :=
  numericU129 Numeric.ok_01_129_a4 Numeric.ok_01_129_a3 Numeric.ok_01_129_a2 Numeric.ok_01_129_b4 Numeric.ok_01_129_b3 Numeric.ok_01_129_b2
private theorem mean01_130 : core data01 dataPacked01 130 = true :=
  numericU130 Numeric.ok_01_130_a4 Numeric.ok_01_130_a3 Numeric.ok_01_130_a2 Numeric.ok_01_130_b4 Numeric.ok_01_130_b3 Numeric.ok_01_130_b2
private theorem mean01_131 : core data01 dataPacked01 131 = true :=
  numericU131 Numeric.ok_01_131_a4 Numeric.ok_01_131_a3 Numeric.ok_01_131_a2 Numeric.ok_01_131_b4 Numeric.ok_01_131_b3 Numeric.ok_01_131_b2
private theorem mean01_132 : core data01 dataPacked01 132 = true :=
  numericU132 Numeric.ok_01_132_a4 Numeric.ok_01_132_a3 Numeric.ok_01_132_a2 Numeric.ok_01_132_b4 Numeric.ok_01_132_b3 Numeric.ok_01_132_b2
private theorem mean01_133 : core data01 dataPacked01 133 = true :=
  numericU133 Numeric.ok_01_133_a4 Numeric.ok_01_133_a3 Numeric.ok_01_133_a2 Numeric.ok_01_133_b4 Numeric.ok_01_133_b3 Numeric.ok_01_133_b2
private theorem mean01_134 : core data01 dataPacked01 134 = true :=
  numericU134 Numeric.ok_01_134_a4 Numeric.ok_01_134_a3 Numeric.ok_01_134_a2 Numeric.ok_01_134_b4 Numeric.ok_01_134_b3 Numeric.ok_01_134_b2
private theorem mean01_135 : core data01 dataPacked01 135 = true :=
  numericU135 Numeric.ok_01_135_a4 Numeric.ok_01_135_a3 Numeric.ok_01_135_a2 Numeric.ok_01_135_b4 Numeric.ok_01_135_b3 Numeric.ok_01_135_b2

theorem spanE01V128 : Segment data01 dataPacked01 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean01_128)
  (single mean01_129))
  (join 130 1 1
  (single mean01_130)
  (single mean01_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean01_132)
  (single mean01_133))
  (join 134 1 1
  (single mean01_134)
  (single mean01_135))))

private theorem mean01_136 : core data01 dataPacked01 136 = true :=
  numericU136 Numeric.ok_01_136_a4 Numeric.ok_01_136_a3 Numeric.ok_01_136_a2 Numeric.ok_01_136_b4 Numeric.ok_01_136_b3 Numeric.ok_01_136_b2
private theorem mean01_137 : core data01 dataPacked01 137 = true :=
  numericU137 Numeric.ok_01_137_a4 Numeric.ok_01_137_a3 Numeric.ok_01_137_a2 Numeric.ok_01_137_b4 Numeric.ok_01_137_b3 Numeric.ok_01_137_b2
private theorem mean01_138 : core data01 dataPacked01 138 = true :=
  numericU138 Numeric.ok_01_138_a4 Numeric.ok_01_138_a3 Numeric.ok_01_138_a2 Numeric.ok_01_138_b4 Numeric.ok_01_138_b3 Numeric.ok_01_138_b2
private theorem mean01_139 : core data01 dataPacked01 139 = true :=
  numericU139 Numeric.ok_01_139_a4 Numeric.ok_01_139_a3 Numeric.ok_01_139_a2 Numeric.ok_01_139_b4 Numeric.ok_01_139_b3 Numeric.ok_01_139_b2
private theorem mean01_140 : core data01 dataPacked01 140 = true :=
  numericU140 Numeric.ok_01_140_a4 Numeric.ok_01_140_a3 Numeric.ok_01_140_a2 Numeric.ok_01_140_b4 Numeric.ok_01_140_b3 Numeric.ok_01_140_b2
private theorem mean01_141 : core data01 dataPacked01 141 = true :=
  numericU141 Numeric.ok_01_141_a4 Numeric.ok_01_141_a3 Numeric.ok_01_141_a2 Numeric.ok_01_141_b4 Numeric.ok_01_141_b3 Numeric.ok_01_141_b2
private theorem mean01_142 : core data01 dataPacked01 142 = true :=
  numericU142 Numeric.ok_01_142_a4 Numeric.ok_01_142_a3 Numeric.ok_01_142_a2 Numeric.ok_01_142_b4 Numeric.ok_01_142_b3 Numeric.ok_01_142_b2
private theorem mean01_143 : core data01 dataPacked01 143 = true :=
  numericU143 Numeric.ok_01_143_a4 Numeric.ok_01_143_a3 Numeric.ok_01_143_a2 Numeric.ok_01_143_b4 Numeric.ok_01_143_b3 Numeric.ok_01_143_b2

theorem spanE01V136 : Segment data01 dataPacked01 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean01_136)
  (single mean01_137))
  (join 138 1 1
  (single mean01_138)
  (single mean01_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean01_140)
  (single mean01_141))
  (join 142 1 1
  (single mean01_142)
  (single mean01_143))))

private theorem mean01_144 : core data01 dataPacked01 144 = true :=
  numericU144 Numeric.ok_01_144_a4 Numeric.ok_01_144_a3 Numeric.ok_01_144_a2 Numeric.ok_01_144_b4 Numeric.ok_01_144_b3 Numeric.ok_01_144_b2
private theorem mean01_145 : core data01 dataPacked01 145 = true :=
  numericU145 Numeric.ok_01_145_a4 Numeric.ok_01_145_a3 Numeric.ok_01_145_a2 Numeric.ok_01_145_b4 Numeric.ok_01_145_b3 Numeric.ok_01_145_b2
private theorem mean01_146 : core data01 dataPacked01 146 = true :=
  numericU146 Numeric.ok_01_146_a4 Numeric.ok_01_146_a3 Numeric.ok_01_146_a2 Numeric.ok_01_146_b4 Numeric.ok_01_146_b3 Numeric.ok_01_146_b2
private theorem mean01_147 : core data01 dataPacked01 147 = true :=
  numericU147 Numeric.ok_01_147_a4 Numeric.ok_01_147_a3 Numeric.ok_01_147_a2 Numeric.ok_01_147_b4 Numeric.ok_01_147_b3 Numeric.ok_01_147_b2
private theorem mean01_148 : core data01 dataPacked01 148 = true :=
  numericU148 Numeric.ok_01_148_a4 Numeric.ok_01_148_a3 Numeric.ok_01_148_a2 Numeric.ok_01_148_b4 Numeric.ok_01_148_b3 Numeric.ok_01_148_b2
private theorem mean01_149 : core data01 dataPacked01 149 = true :=
  numericU149 Numeric.ok_01_149_a4 Numeric.ok_01_149_a3 Numeric.ok_01_149_a2 Numeric.ok_01_149_b4 Numeric.ok_01_149_b3 Numeric.ok_01_149_b2
private theorem mean01_150 : core data01 dataPacked01 150 = true :=
  numericU150 Numeric.ok_01_150_a4 Numeric.ok_01_150_a3 Numeric.ok_01_150_a2 Numeric.ok_01_150_b4 Numeric.ok_01_150_b3 Numeric.ok_01_150_b2
private theorem mean01_151 : core data01 dataPacked01 151 = true :=
  numericU151 Numeric.ok_01_151_a4 Numeric.ok_01_151_a3 Numeric.ok_01_151_a2 Numeric.ok_01_151_b4 Numeric.ok_01_151_b3 Numeric.ok_01_151_b2

theorem spanE01V144 : Segment data01 dataPacked01 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean01_144)
  (single mean01_145))
  (join 146 1 1
  (single mean01_146)
  (single mean01_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean01_148)
  (single mean01_149))
  (join 150 1 1
  (single mean01_150)
  (single mean01_151))))

private theorem mean01_152 : core data01 dataPacked01 152 = true :=
  numericU152 Numeric.ok_01_152_a4 Numeric.ok_01_152_a3 Numeric.ok_01_152_a2 Numeric.ok_01_152_b4 Numeric.ok_01_152_b3 Numeric.ok_01_152_b2
private theorem mean01_153 : core data01 dataPacked01 153 = true :=
  numericU153 Numeric.ok_01_153_a4 Numeric.ok_01_153_a3 Numeric.ok_01_153_a2 Numeric.ok_01_153_b4 Numeric.ok_01_153_b3 Numeric.ok_01_153_b2
private theorem mean01_154 : core data01 dataPacked01 154 = true :=
  numericU154 Numeric.ok_01_154_a4 Numeric.ok_01_154_a3 Numeric.ok_01_154_a2 Numeric.ok_01_154_b4 Numeric.ok_01_154_b3 Numeric.ok_01_154_b2
private theorem mean01_155 : core data01 dataPacked01 155 = true :=
  numericU155 Numeric.ok_01_155_a4 Numeric.ok_01_155_a3 Numeric.ok_01_155_a2 Numeric.ok_01_155_b4 Numeric.ok_01_155_b3 Numeric.ok_01_155_b2
private theorem mean01_156 : core data01 dataPacked01 156 = true :=
  numericU156 Numeric.ok_01_156_a4 Numeric.ok_01_156_a3 Numeric.ok_01_156_a2 Numeric.ok_01_156_b4 Numeric.ok_01_156_b3 Numeric.ok_01_156_b2
private theorem mean01_157 : core data01 dataPacked01 157 = true :=
  numericU157 Numeric.ok_01_157_a4 Numeric.ok_01_157_a3 Numeric.ok_01_157_a2 Numeric.ok_01_157_b4 Numeric.ok_01_157_b3 Numeric.ok_01_157_b2
private theorem mean01_158 : core data01 dataPacked01 158 = true :=
  numericU158 Numeric.ok_01_158_a4 Numeric.ok_01_158_a3 Numeric.ok_01_158_a2 Numeric.ok_01_158_b4 Numeric.ok_01_158_b3 Numeric.ok_01_158_b2
private theorem mean01_159 : core data01 dataPacked01 159 = true :=
  numericU159 Numeric.ok_01_159_a4 Numeric.ok_01_159_a3 Numeric.ok_01_159_a2 Numeric.ok_01_159_b4 Numeric.ok_01_159_b3 Numeric.ok_01_159_b2

theorem spanE01V152 : Segment data01 dataPacked01 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean01_152)
  (single mean01_153))
  (join 154 1 1
  (single mean01_154)
  (single mean01_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean01_156)
  (single mean01_157))
  (join 158 1 1
  (single mean01_158)
  (single mean01_159))))

private theorem mean01_160 : core data01 dataPacked01 160 = true :=
  numericU160 Numeric.ok_01_160_a4 Numeric.ok_01_160_a3 Numeric.ok_01_160_a2 Numeric.ok_01_160_b4 Numeric.ok_01_160_b3 Numeric.ok_01_160_b2
private theorem mean01_161 : core data01 dataPacked01 161 = true :=
  numericU161 Numeric.ok_01_161_a4 Numeric.ok_01_161_a3 Numeric.ok_01_161_a2 Numeric.ok_01_161_b4 Numeric.ok_01_161_b3 Numeric.ok_01_161_b2
private theorem mean01_162 : core data01 dataPacked01 162 = true :=
  numericU162 Numeric.ok_01_162_a4 Numeric.ok_01_162_a3 Numeric.ok_01_162_a2 Numeric.ok_01_162_b4 Numeric.ok_01_162_b3 Numeric.ok_01_162_b2
private theorem mean01_163 : core data01 dataPacked01 163 = true :=
  numericU163 Numeric.ok_01_163_a4 Numeric.ok_01_163_a3 Numeric.ok_01_163_a2 Numeric.ok_01_163_b4 Numeric.ok_01_163_b3 Numeric.ok_01_163_b2
private theorem mean01_164 : core data01 dataPacked01 164 = true :=
  numericU164 Numeric.ok_01_164_a4 Numeric.ok_01_164_a3 Numeric.ok_01_164_a2 Numeric.ok_01_164_b4 Numeric.ok_01_164_b3 Numeric.ok_01_164_b2
private theorem mean01_165 : core data01 dataPacked01 165 = true :=
  numericU165 Numeric.ok_01_165_a4 Numeric.ok_01_165_a3 Numeric.ok_01_165_a2 Numeric.ok_01_165_b4 Numeric.ok_01_165_b3 Numeric.ok_01_165_b2
private theorem mean01_166 : core data01 dataPacked01 166 = true :=
  numericU166 Numeric.ok_01_166_a4 Numeric.ok_01_166_a3 Numeric.ok_01_166_a2 Numeric.ok_01_166_b4 Numeric.ok_01_166_b3 Numeric.ok_01_166_b2
private theorem mean01_167 : core data01 dataPacked01 167 = true :=
  numericU167 Numeric.ok_01_167_a4 Numeric.ok_01_167_a3 Numeric.ok_01_167_a2 Numeric.ok_01_167_b4 Numeric.ok_01_167_b3 Numeric.ok_01_167_b2

theorem spanE01V160 : Segment data01 dataPacked01 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean01_160)
  (single mean01_161))
  (join 162 1 1
  (single mean01_162)
  (single mean01_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean01_164)
  (single mean01_165))
  (join 166 1 1
  (single mean01_166)
  (single mean01_167))))

private theorem mean01_168 : core data01 dataPacked01 168 = true :=
  numericU168 Numeric.ok_01_168_a4 Numeric.ok_01_168_a3 Numeric.ok_01_168_a2 Numeric.ok_01_168_b4 Numeric.ok_01_168_b3 Numeric.ok_01_168_b2
private theorem mean01_169 : core data01 dataPacked01 169 = true :=
  numericU169 Numeric.ok_01_169_a4 Numeric.ok_01_169_a3 Numeric.ok_01_169_a2 Numeric.ok_01_169_b4 Numeric.ok_01_169_b3 Numeric.ok_01_169_b2
private theorem mean01_170 : core data01 dataPacked01 170 = true :=
  numericU170 Numeric.ok_01_170_a4 Numeric.ok_01_170_a3 Numeric.ok_01_170_a2 Numeric.ok_01_170_b4 Numeric.ok_01_170_b3 Numeric.ok_01_170_b2
private theorem mean01_171 : core data01 dataPacked01 171 = true :=
  numericU171 Numeric.ok_01_171_a4 Numeric.ok_01_171_a3 Numeric.ok_01_171_a2 Numeric.ok_01_171_b4 Numeric.ok_01_171_b3 Numeric.ok_01_171_b2
private theorem mean01_172 : core data01 dataPacked01 172 = true :=
  numericU172 Numeric.ok_01_172_a4 Numeric.ok_01_172_a3 Numeric.ok_01_172_a2 Numeric.ok_01_172_b4 Numeric.ok_01_172_b3 Numeric.ok_01_172_b2
private theorem mean01_173 : core data01 dataPacked01 173 = true :=
  numericU173 Numeric.ok_01_173_a4 Numeric.ok_01_173_a3 Numeric.ok_01_173_a2 Numeric.ok_01_173_b4 Numeric.ok_01_173_b3 Numeric.ok_01_173_b2
private theorem mean01_174 : core data01 dataPacked01 174 = true :=
  numericU174 Numeric.ok_01_174_a4 Numeric.ok_01_174_a3 Numeric.ok_01_174_a2 Numeric.ok_01_174_b4 Numeric.ok_01_174_b3 Numeric.ok_01_174_b2
private theorem mean01_175 : core data01 dataPacked01 175 = true :=
  numericU175 Numeric.ok_01_175_a4 Numeric.ok_01_175_a3 Numeric.ok_01_175_a2 Numeric.ok_01_175_b4 Numeric.ok_01_175_b3 Numeric.ok_01_175_b2

theorem spanE01V168 : Segment data01 dataPacked01 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean01_168)
  (single mean01_169))
  (join 170 1 1
  (single mean01_170)
  (single mean01_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean01_172)
  (single mean01_173))
  (join 174 1 1
  (single mean01_174)
  (single mean01_175))))

private theorem mean01_176 : core data01 dataPacked01 176 = true :=
  numericU176 Numeric.ok_01_176_a4 Numeric.ok_01_176_a3 Numeric.ok_01_176_a2 Numeric.ok_01_176_b4 Numeric.ok_01_176_b3 Numeric.ok_01_176_b2
private theorem mean01_177 : core data01 dataPacked01 177 = true :=
  numericU177 Numeric.ok_01_177_a4 Numeric.ok_01_177_a3 Numeric.ok_01_177_a2 Numeric.ok_01_177_b4 Numeric.ok_01_177_b3 Numeric.ok_01_177_b2
private theorem mean01_178 : core data01 dataPacked01 178 = true :=
  numericU178 Numeric.ok_01_178_a4 Numeric.ok_01_178_a3 Numeric.ok_01_178_a2 Numeric.ok_01_178_b4 Numeric.ok_01_178_b3 Numeric.ok_01_178_b2
private theorem mean01_179 : core data01 dataPacked01 179 = true :=
  numericU179 Numeric.ok_01_179_a4 Numeric.ok_01_179_a3 Numeric.ok_01_179_a2 Numeric.ok_01_179_b4 Numeric.ok_01_179_b3 Numeric.ok_01_179_b2
private theorem mean01_180 : core data01 dataPacked01 180 = true :=
  numericU180 Numeric.ok_01_180_a4 Numeric.ok_01_180_a3 Numeric.ok_01_180_a2 Numeric.ok_01_180_b4 Numeric.ok_01_180_b3 Numeric.ok_01_180_b2
private theorem mean01_181 : core data01 dataPacked01 181 = true :=
  numericU181 Numeric.ok_01_181_a4 Numeric.ok_01_181_a3 Numeric.ok_01_181_a2 Numeric.ok_01_181_b4 Numeric.ok_01_181_b3 Numeric.ok_01_181_b2
private theorem mean01_182 : core data01 dataPacked01 182 = true :=
  numericU182 Numeric.ok_01_182_a4 Numeric.ok_01_182_a3 Numeric.ok_01_182_a2 Numeric.ok_01_182_b4 Numeric.ok_01_182_b3 Numeric.ok_01_182_b2
private theorem mean01_183 : core data01 dataPacked01 183 = true :=
  numericU183 Numeric.ok_01_183_a4 Numeric.ok_01_183_a3 Numeric.ok_01_183_a2 Numeric.ok_01_183_b4 Numeric.ok_01_183_b3 Numeric.ok_01_183_b2

theorem spanE01V176 : Segment data01 dataPacked01 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean01_176)
  (single mean01_177))
  (join 178 1 1
  (single mean01_178)
  (single mean01_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean01_180)
  (single mean01_181))
  (join 182 1 1
  (single mean01_182)
  (single mean01_183))))

private theorem mean01_184 : core data01 dataPacked01 184 = true :=
  numericU184 Numeric.ok_01_184_a4 Numeric.ok_01_184_a3 Numeric.ok_01_184_a2 Numeric.ok_01_184_b4 Numeric.ok_01_184_b3 Numeric.ok_01_184_b2
private theorem mean01_185 : core data01 dataPacked01 185 = true :=
  numericU185 Numeric.ok_01_185_a4 Numeric.ok_01_185_a3 Numeric.ok_01_185_a2 Numeric.ok_01_185_b4 Numeric.ok_01_185_b3 Numeric.ok_01_185_b2
private theorem mean01_186 : core data01 dataPacked01 186 = true :=
  numericU186 Numeric.ok_01_186_a4 Numeric.ok_01_186_a3 Numeric.ok_01_186_a2 Numeric.ok_01_186_b4 Numeric.ok_01_186_b3 Numeric.ok_01_186_b2
private theorem mean01_187 : core data01 dataPacked01 187 = true :=
  numericU187 Numeric.ok_01_187_a4 Numeric.ok_01_187_a3 Numeric.ok_01_187_a2 Numeric.ok_01_187_b4 Numeric.ok_01_187_b3 Numeric.ok_01_187_b2
private theorem mean01_188 : core data01 dataPacked01 188 = true :=
  numericU188 Numeric.ok_01_188_a4 Numeric.ok_01_188_a3 Numeric.ok_01_188_a2 Numeric.ok_01_188_b4 Numeric.ok_01_188_b3 Numeric.ok_01_188_b2
private theorem mean01_189 : core data01 dataPacked01 189 = true :=
  numericU189 Numeric.ok_01_189_a4 Numeric.ok_01_189_a3 Numeric.ok_01_189_a2 Numeric.ok_01_189_b4 Numeric.ok_01_189_b3 Numeric.ok_01_189_b2
private theorem mean01_190 : core data01 dataPacked01 190 = true :=
  numericU190 Numeric.ok_01_190_a4 Numeric.ok_01_190_a3 Numeric.ok_01_190_a2 Numeric.ok_01_190_b4 Numeric.ok_01_190_b3 Numeric.ok_01_190_b2
private theorem mean01_191 : core data01 dataPacked01 191 = true :=
  numericU191 Numeric.ok_01_191_a4 Numeric.ok_01_191_a3 Numeric.ok_01_191_a2 Numeric.ok_01_191_b4 Numeric.ok_01_191_b3 Numeric.ok_01_191_b2

theorem spanE01V184 : Segment data01 dataPacked01 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean01_184)
  (single mean01_185))
  (join 186 1 1
  (single mean01_186)
  (single mean01_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean01_188)
  (single mean01_189))
  (join 190 1 1
  (single mean01_190)
  (single mean01_191))))

private theorem mean01_192 : core data01 dataPacked01 192 = true :=
  numericU192 Numeric.ok_01_192_a4 Numeric.ok_01_192_a3 Numeric.ok_01_192_a2 Numeric.ok_01_192_b4 Numeric.ok_01_192_b3 Numeric.ok_01_192_b2
private theorem mean01_193 : core data01 dataPacked01 193 = true :=
  numericU193 Numeric.ok_01_193_a4 Numeric.ok_01_193_a3 Numeric.ok_01_193_a2 Numeric.ok_01_193_b4 Numeric.ok_01_193_b3 Numeric.ok_01_193_b2
private theorem mean01_194 : core data01 dataPacked01 194 = true :=
  numericU194 Numeric.ok_01_194_a4 Numeric.ok_01_194_a3 Numeric.ok_01_194_a2 Numeric.ok_01_194_b4 Numeric.ok_01_194_b3 Numeric.ok_01_194_b2
private theorem mean01_195 : core data01 dataPacked01 195 = true :=
  numericU195 Numeric.ok_01_195_a4 Numeric.ok_01_195_a3 Numeric.ok_01_195_a2 Numeric.ok_01_195_b4 Numeric.ok_01_195_b3 Numeric.ok_01_195_b2
private theorem mean01_196 : core data01 dataPacked01 196 = true :=
  numericU196 Numeric.ok_01_196_a4 Numeric.ok_01_196_a3 Numeric.ok_01_196_a2 Numeric.ok_01_196_b4 Numeric.ok_01_196_b3 Numeric.ok_01_196_b2
private theorem mean01_197 : core data01 dataPacked01 197 = true :=
  numericU197 Numeric.ok_01_197_a4 Numeric.ok_01_197_a3 Numeric.ok_01_197_a2 Numeric.ok_01_197_b4 Numeric.ok_01_197_b3 Numeric.ok_01_197_b2
private theorem mean01_198 : core data01 dataPacked01 198 = true :=
  numericU198 Numeric.ok_01_198_a4 Numeric.ok_01_198_a3 Numeric.ok_01_198_a2 Numeric.ok_01_198_b4 Numeric.ok_01_198_b3 Numeric.ok_01_198_b2
private theorem mean01_199 : core data01 dataPacked01 199 = true :=
  numericU199 Numeric.ok_01_199_a4 Numeric.ok_01_199_a3 Numeric.ok_01_199_a2 Numeric.ok_01_199_b4 Numeric.ok_01_199_b3 Numeric.ok_01_199_b2

theorem spanE01V192 : Segment data01 dataPacked01 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean01_192)
  (single mean01_193))
  (join 194 1 1
  (single mean01_194)
  (single mean01_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean01_196)
  (single mean01_197))
  (join 198 1 1
  (single mean01_198)
  (single mean01_199))))

private theorem mean01_200 : core data01 dataPacked01 200 = true :=
  numericU200 Numeric.ok_01_200_a4 Numeric.ok_01_200_a3 Numeric.ok_01_200_b4 Numeric.ok_01_200_b3
private theorem mean01_201 : core data01 dataPacked01 201 = true :=
  numericU201 Numeric.ok_01_201_a4 Numeric.ok_01_201_a3 Numeric.ok_01_201_b4 Numeric.ok_01_201_b3
private theorem mean01_202 : core data01 dataPacked01 202 = true :=
  numericU202 Numeric.ok_01_202_a4 Numeric.ok_01_202_a3 Numeric.ok_01_202_b4 Numeric.ok_01_202_b3
private theorem mean01_203 : core data01 dataPacked01 203 = true :=
  numericU203 Numeric.ok_01_203_a4 Numeric.ok_01_203_a3 Numeric.ok_01_203_b4 Numeric.ok_01_203_b3
private theorem mean01_204 : core data01 dataPacked01 204 = true :=
  numericU204 Numeric.ok_01_204_a4 Numeric.ok_01_204_a3 Numeric.ok_01_204_b4 Numeric.ok_01_204_b3
private theorem mean01_205 : core data01 dataPacked01 205 = true :=
  numericU205 Numeric.ok_01_205_a4 Numeric.ok_01_205_a3 Numeric.ok_01_205_b4 Numeric.ok_01_205_b3
private theorem mean01_206 : core data01 dataPacked01 206 = true :=
  numericU206 Numeric.ok_01_206_a4 Numeric.ok_01_206_a3 Numeric.ok_01_206_b4 Numeric.ok_01_206_b3
private theorem mean01_207 : core data01 dataPacked01 207 = true :=
  numericU207 Numeric.ok_01_207_a4 Numeric.ok_01_207_a3 Numeric.ok_01_207_b4 Numeric.ok_01_207_b3

theorem spanE01V200 : Segment data01 dataPacked01 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean01_200)
  (single mean01_201))
  (join 202 1 1
  (single mean01_202)
  (single mean01_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean01_204)
  (single mean01_205))
  (join 206 1 1
  (single mean01_206)
  (single mean01_207))))

private theorem mean01_208 : core data01 dataPacked01 208 = true :=
  numericU208 Numeric.ok_01_208_a4 Numeric.ok_01_208_a3 Numeric.ok_01_208_b4 Numeric.ok_01_208_b3
private theorem mean01_209 : core data01 dataPacked01 209 = true :=
  numericU209 Numeric.ok_01_209_a4 Numeric.ok_01_209_a3 Numeric.ok_01_209_b4 Numeric.ok_01_209_b3
private theorem mean01_210 : core data01 dataPacked01 210 = true :=
  numericU210 Numeric.ok_01_210_a4 Numeric.ok_01_210_a3 Numeric.ok_01_210_b4 Numeric.ok_01_210_b3
private theorem mean01_211 : core data01 dataPacked01 211 = true :=
  numericU211 Numeric.ok_01_211_a4 Numeric.ok_01_211_a3 Numeric.ok_01_211_b4 Numeric.ok_01_211_b3
private theorem mean01_212 : core data01 dataPacked01 212 = true :=
  numericU212 Numeric.ok_01_212_a4 Numeric.ok_01_212_a3 Numeric.ok_01_212_b4 Numeric.ok_01_212_b3
private theorem mean01_213 : core data01 dataPacked01 213 = true :=
  numericU213 Numeric.ok_01_213_a4 Numeric.ok_01_213_a3 Numeric.ok_01_213_b4 Numeric.ok_01_213_b3
private theorem mean01_214 : core data01 dataPacked01 214 = true :=
  numericU214 Numeric.ok_01_214_a4 Numeric.ok_01_214_a3 Numeric.ok_01_214_b4 Numeric.ok_01_214_b3
private theorem mean01_215 : core data01 dataPacked01 215 = true :=
  numericU215 Numeric.ok_01_215_a4 Numeric.ok_01_215_a3 Numeric.ok_01_215_b4 Numeric.ok_01_215_b3

theorem spanE01V208 : Segment data01 dataPacked01 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean01_208)
  (single mean01_209))
  (join 210 1 1
  (single mean01_210)
  (single mean01_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean01_212)
  (single mean01_213))
  (join 214 1 1
  (single mean01_214)
  (single mean01_215))))

private theorem mean01_216 : core data01 dataPacked01 216 = true :=
  numericU216 Numeric.ok_01_216_a4 Numeric.ok_01_216_a3 Numeric.ok_01_216_b4 Numeric.ok_01_216_b3
private theorem mean01_217 : core data01 dataPacked01 217 = true :=
  numericU217 Numeric.ok_01_217_a4 Numeric.ok_01_217_a3 Numeric.ok_01_217_b4 Numeric.ok_01_217_b3
private theorem mean01_218 : core data01 dataPacked01 218 = true :=
  numericU218 Numeric.ok_01_218_a4 Numeric.ok_01_218_a3 Numeric.ok_01_218_b4 Numeric.ok_01_218_b3
private theorem mean01_219 : core data01 dataPacked01 219 = true :=
  numericU219 Numeric.ok_01_219_a4 Numeric.ok_01_219_a3 Numeric.ok_01_219_b4 Numeric.ok_01_219_b3
private theorem mean01_220 : core data01 dataPacked01 220 = true :=
  numericU220 Numeric.ok_01_220_a4 Numeric.ok_01_220_a3 Numeric.ok_01_220_b4 Numeric.ok_01_220_b3
private theorem mean01_221 : core data01 dataPacked01 221 = true :=
  numericU221 Numeric.ok_01_221_a4 Numeric.ok_01_221_a3 Numeric.ok_01_221_b4 Numeric.ok_01_221_b3
private theorem mean01_222 : core data01 dataPacked01 222 = true :=
  numericU222 Numeric.ok_01_222_a4 Numeric.ok_01_222_a3 Numeric.ok_01_222_b4 Numeric.ok_01_222_b3
private theorem mean01_223 : core data01 dataPacked01 223 = true :=
  numericU223 Numeric.ok_01_223_a4 Numeric.ok_01_223_a3 Numeric.ok_01_223_b4 Numeric.ok_01_223_b3

theorem spanE01V216 : Segment data01 dataPacked01 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean01_216)
  (single mean01_217))
  (join 218 1 1
  (single mean01_218)
  (single mean01_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean01_220)
  (single mean01_221))
  (join 222 1 1
  (single mean01_222)
  (single mean01_223))))

private theorem mean01_224 : core data01 dataPacked01 224 = true :=
  numericU224 Numeric.ok_01_224_a4 Numeric.ok_01_224_a3 Numeric.ok_01_224_b4 Numeric.ok_01_224_b3
private theorem mean01_225 : core data01 dataPacked01 225 = true :=
  numericU225 Numeric.ok_01_225_a4 Numeric.ok_01_225_a3 Numeric.ok_01_225_b4 Numeric.ok_01_225_b3
private theorem mean01_226 : core data01 dataPacked01 226 = true :=
  numericU226 Numeric.ok_01_226_a4 Numeric.ok_01_226_a3 Numeric.ok_01_226_b4 Numeric.ok_01_226_b3
private theorem mean01_227 : core data01 dataPacked01 227 = true :=
  numericU227 Numeric.ok_01_227_a4 Numeric.ok_01_227_a3 Numeric.ok_01_227_b4 Numeric.ok_01_227_b3
private theorem mean01_228 : core data01 dataPacked01 228 = true :=
  numericU228 Numeric.ok_01_228_a4 Numeric.ok_01_228_a3 Numeric.ok_01_228_b4 Numeric.ok_01_228_b3
private theorem mean01_229 : core data01 dataPacked01 229 = true :=
  numericU229 Numeric.ok_01_229_a4 Numeric.ok_01_229_a3 Numeric.ok_01_229_b4 Numeric.ok_01_229_b3
private theorem mean01_230 : core data01 dataPacked01 230 = true :=
  numericU230 Numeric.ok_01_230_a4 Numeric.ok_01_230_a3 Numeric.ok_01_230_b4 Numeric.ok_01_230_b3
private theorem mean01_231 : core data01 dataPacked01 231 = true :=
  numericU231 Numeric.ok_01_231_a4 Numeric.ok_01_231_a3 Numeric.ok_01_231_b4 Numeric.ok_01_231_b3

theorem spanE01V224 : Segment data01 dataPacked01 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean01_224)
  (single mean01_225))
  (join 226 1 1
  (single mean01_226)
  (single mean01_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean01_228)
  (single mean01_229))
  (join 230 1 1
  (single mean01_230)
  (single mean01_231))))

private theorem mean01_232 : core data01 dataPacked01 232 = true :=
  numericU232 Numeric.ok_01_232_a4 Numeric.ok_01_232_a3 Numeric.ok_01_232_b4 Numeric.ok_01_232_b3
private theorem mean01_233 : core data01 dataPacked01 233 = true :=
  numericU233 Numeric.ok_01_233_a4 Numeric.ok_01_233_a3 Numeric.ok_01_233_b4 Numeric.ok_01_233_b3
private theorem mean01_234 : core data01 dataPacked01 234 = true :=
  numericU234 Numeric.ok_01_234_a4 Numeric.ok_01_234_a3 Numeric.ok_01_234_b4 Numeric.ok_01_234_b3
private theorem mean01_235 : core data01 dataPacked01 235 = true :=
  numericU235 Numeric.ok_01_235_a4 Numeric.ok_01_235_a3 Numeric.ok_01_235_b4 Numeric.ok_01_235_b3
private theorem mean01_236 : core data01 dataPacked01 236 = true :=
  numericU236 Numeric.ok_01_236_a4 Numeric.ok_01_236_a3 Numeric.ok_01_236_b4 Numeric.ok_01_236_b3
private theorem mean01_237 : core data01 dataPacked01 237 = true :=
  numericU237 Numeric.ok_01_237_a4 Numeric.ok_01_237_a3 Numeric.ok_01_237_b4 Numeric.ok_01_237_b3
private theorem mean01_238 : core data01 dataPacked01 238 = true :=
  numericU238 Numeric.ok_01_238_a4 Numeric.ok_01_238_a3 Numeric.ok_01_238_b4 Numeric.ok_01_238_b3
private theorem mean01_239 : core data01 dataPacked01 239 = true :=
  numericU239 Numeric.ok_01_239_a4 Numeric.ok_01_239_a3 Numeric.ok_01_239_b4 Numeric.ok_01_239_b3

theorem spanE01V232 : Segment data01 dataPacked01 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean01_232)
  (single mean01_233))
  (join 234 1 1
  (single mean01_234)
  (single mean01_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean01_236)
  (single mean01_237))
  (join 238 1 1
  (single mean01_238)
  (single mean01_239))))

private theorem mean01_240 : core data01 dataPacked01 240 = true :=
  numericU240 Numeric.ok_01_240_a4 Numeric.ok_01_240_a3 Numeric.ok_01_240_b4 Numeric.ok_01_240_b3
private theorem mean01_241 : core data01 dataPacked01 241 = true :=
  numericU241 Numeric.ok_01_241_a4 Numeric.ok_01_241_a3 Numeric.ok_01_241_b4 Numeric.ok_01_241_b3
private theorem mean01_242 : core data01 dataPacked01 242 = true :=
  numericU242 Numeric.ok_01_242_a4 Numeric.ok_01_242_a3 Numeric.ok_01_242_b4 Numeric.ok_01_242_b3
private theorem mean01_243 : core data01 dataPacked01 243 = true :=
  numericU243 Numeric.ok_01_243_a4 Numeric.ok_01_243_a3 Numeric.ok_01_243_b4 Numeric.ok_01_243_b3
private theorem mean01_244 : core data01 dataPacked01 244 = true :=
  numericU244 Numeric.ok_01_244_a4 Numeric.ok_01_244_a3 Numeric.ok_01_244_b4 Numeric.ok_01_244_b3
private theorem mean01_245 : core data01 dataPacked01 245 = true :=
  numericU245 Numeric.ok_01_245_a4 Numeric.ok_01_245_a3 Numeric.ok_01_245_b4 Numeric.ok_01_245_b3
private theorem mean01_246 : core data01 dataPacked01 246 = true :=
  numericU246 Numeric.ok_01_246_a4 Numeric.ok_01_246_a3 Numeric.ok_01_246_b4 Numeric.ok_01_246_b3
private theorem mean01_247 : core data01 dataPacked01 247 = true :=
  numericU247 Numeric.ok_01_247_a4 Numeric.ok_01_247_a3 Numeric.ok_01_247_b4 Numeric.ok_01_247_b3

theorem spanE01V240 : Segment data01 dataPacked01 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean01_240)
  (single mean01_241))
  (join 242 1 1
  (single mean01_242)
  (single mean01_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean01_244)
  (single mean01_245))
  (join 246 1 1
  (single mean01_246)
  (single mean01_247))))

private theorem mean01_248 : core data01 dataPacked01 248 = true :=
  numericU248 Numeric.ok_01_248_a4 Numeric.ok_01_248_a3 Numeric.ok_01_248_b4 Numeric.ok_01_248_b3
private theorem mean01_249 : core data01 dataPacked01 249 = true :=
  numericU249 Numeric.ok_01_249_a4 Numeric.ok_01_249_a3 Numeric.ok_01_249_b4 Numeric.ok_01_249_b3
private theorem mean01_250 : core data01 dataPacked01 250 = true :=
  numericU250 Numeric.ok_01_250_a4 Numeric.ok_01_250_a3 Numeric.ok_01_250_b4 Numeric.ok_01_250_b3
private theorem mean01_251 : core data01 dataPacked01 251 = true :=
  numericU251 Numeric.ok_01_251_a4 Numeric.ok_01_251_a3 Numeric.ok_01_251_b4 Numeric.ok_01_251_b3
private theorem mean01_252 : core data01 dataPacked01 252 = true :=
  numericU252 Numeric.ok_01_252_a4 Numeric.ok_01_252_a3 Numeric.ok_01_252_b4 Numeric.ok_01_252_b3
private theorem mean01_253 : core data01 dataPacked01 253 = true :=
  numericU253 Numeric.ok_01_253_a4 Numeric.ok_01_253_a3 Numeric.ok_01_253_b4 Numeric.ok_01_253_b3
private theorem mean01_254 : core data01 dataPacked01 254 = true :=
  numericU254 Numeric.ok_01_254_a4 Numeric.ok_01_254_a3 Numeric.ok_01_254_b4 Numeric.ok_01_254_b3
private theorem mean01_255 : core data01 dataPacked01 255 = true :=
  numericU255 Numeric.ok_01_255_a4 Numeric.ok_01_255_a3 Numeric.ok_01_255_b4 Numeric.ok_01_255_b3

theorem spanE01V248 : Segment data01 dataPacked01 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean01_248)
  (single mean01_249))
  (join 250 1 1
  (single mean01_250)
  (single mean01_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean01_252)
  (single mean01_253))
  (join 254 1 1
  (single mean01_254)
  (single mean01_255))))


end Reservations.Exterior.CertKernel.Ultra
