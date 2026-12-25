import Reservations.UltraData10
import Reservations.TestU080
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E10V120
import Reservations.Numeric.E10V128
import Reservations.Numeric.E10V136
import Reservations.Numeric.E10V144
import Reservations.Numeric.E10V152
import Reservations.Numeric.E10V160
import Reservations.Numeric.E10V168
import Reservations.Numeric.E10V176
import Reservations.Numeric.E10V184
import Reservations.Numeric.E10V192
import Reservations.Numeric.E10V200
import Reservations.Numeric.E10V208
import Reservations.Numeric.E10V216
import Reservations.Numeric.E10V224
import Reservations.Numeric.E10V232
import Reservations.Numeric.E10V240
import Reservations.Numeric.E10V248
import Reservations.Numeric.E10V256
import Reservations.Numeric.E10V264
import Reservations.Numeric.E10V272
import Reservations.Numeric.E10V280
import Reservations.Numeric.E10V288
import Reservations.Numeric.E10V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean10_120 : core data10 dataPacked10 120 = true :=
  numericU120 Numeric.ok_10_120_a4 Numeric.ok_10_120_a3 Numeric.ok_10_120_a2 Numeric.ok_10_120_b4 Numeric.ok_10_120_b3 Numeric.ok_10_120_b2
private theorem mean10_121 : core data10 dataPacked10 121 = true :=
  numericU121 Numeric.ok_10_121_a4 Numeric.ok_10_121_a3 Numeric.ok_10_121_a2 Numeric.ok_10_121_b4 Numeric.ok_10_121_b3 Numeric.ok_10_121_b2
private theorem mean10_122 : core data10 dataPacked10 122 = true :=
  numericU122 Numeric.ok_10_122_a4 Numeric.ok_10_122_a3 Numeric.ok_10_122_a2 Numeric.ok_10_122_b4 Numeric.ok_10_122_b3 Numeric.ok_10_122_b2
private theorem mean10_123 : core data10 dataPacked10 123 = true :=
  numericU123 Numeric.ok_10_123_a4 Numeric.ok_10_123_a3 Numeric.ok_10_123_a2 Numeric.ok_10_123_b4 Numeric.ok_10_123_b3 Numeric.ok_10_123_b2
private theorem mean10_124 : core data10 dataPacked10 124 = true :=
  numericU124 Numeric.ok_10_124_a4 Numeric.ok_10_124_a3 Numeric.ok_10_124_a2 Numeric.ok_10_124_b4 Numeric.ok_10_124_b3 Numeric.ok_10_124_b2
private theorem mean10_125 : core data10 dataPacked10 125 = true :=
  numericU125 Numeric.ok_10_125_a4 Numeric.ok_10_125_a3 Numeric.ok_10_125_a2 Numeric.ok_10_125_b4 Numeric.ok_10_125_b3 Numeric.ok_10_125_b2
private theorem mean10_126 : core data10 dataPacked10 126 = true :=
  numericU126 Numeric.ok_10_126_a4 Numeric.ok_10_126_a3 Numeric.ok_10_126_a2 Numeric.ok_10_126_b4 Numeric.ok_10_126_b3 Numeric.ok_10_126_b2
private theorem mean10_127 : core data10 dataPacked10 127 = true :=
  numericU127 Numeric.ok_10_127_a4 Numeric.ok_10_127_a3 Numeric.ok_10_127_a2 Numeric.ok_10_127_b4 Numeric.ok_10_127_b3 Numeric.ok_10_127_b2

theorem spanE10V120 : Segment data10 dataPacked10 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean10_120)
  (single mean10_121))
  (join 122 1 1
  (single mean10_122)
  (single mean10_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean10_124)
  (single mean10_125))
  (join 126 1 1
  (single mean10_126)
  (single mean10_127))))

private theorem mean10_128 : core data10 dataPacked10 128 = true :=
  numericU128 Numeric.ok_10_128_a4 Numeric.ok_10_128_a3 Numeric.ok_10_128_a2 Numeric.ok_10_128_b4 Numeric.ok_10_128_b3 Numeric.ok_10_128_b2
private theorem mean10_129 : core data10 dataPacked10 129 = true :=
  numericU129 Numeric.ok_10_129_a4 Numeric.ok_10_129_a3 Numeric.ok_10_129_a2 Numeric.ok_10_129_b4 Numeric.ok_10_129_b3 Numeric.ok_10_129_b2
private theorem mean10_130 : core data10 dataPacked10 130 = true :=
  numericU130 Numeric.ok_10_130_a4 Numeric.ok_10_130_a3 Numeric.ok_10_130_a2 Numeric.ok_10_130_b4 Numeric.ok_10_130_b3 Numeric.ok_10_130_b2
private theorem mean10_131 : core data10 dataPacked10 131 = true :=
  numericU131 Numeric.ok_10_131_a4 Numeric.ok_10_131_a3 Numeric.ok_10_131_a2 Numeric.ok_10_131_b4 Numeric.ok_10_131_b3 Numeric.ok_10_131_b2
private theorem mean10_132 : core data10 dataPacked10 132 = true :=
  numericU132 Numeric.ok_10_132_a4 Numeric.ok_10_132_a3 Numeric.ok_10_132_a2 Numeric.ok_10_132_b4 Numeric.ok_10_132_b3 Numeric.ok_10_132_b2
private theorem mean10_133 : core data10 dataPacked10 133 = true :=
  numericU133 Numeric.ok_10_133_a4 Numeric.ok_10_133_a3 Numeric.ok_10_133_a2 Numeric.ok_10_133_b4 Numeric.ok_10_133_b3 Numeric.ok_10_133_b2
private theorem mean10_134 : core data10 dataPacked10 134 = true :=
  numericU134 Numeric.ok_10_134_a4 Numeric.ok_10_134_a3 Numeric.ok_10_134_a2 Numeric.ok_10_134_b4 Numeric.ok_10_134_b3 Numeric.ok_10_134_b2
private theorem mean10_135 : core data10 dataPacked10 135 = true :=
  numericU135 Numeric.ok_10_135_a4 Numeric.ok_10_135_a3 Numeric.ok_10_135_a2 Numeric.ok_10_135_b4 Numeric.ok_10_135_b3 Numeric.ok_10_135_b2

theorem spanE10V128 : Segment data10 dataPacked10 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean10_128)
  (single mean10_129))
  (join 130 1 1
  (single mean10_130)
  (single mean10_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean10_132)
  (single mean10_133))
  (join 134 1 1
  (single mean10_134)
  (single mean10_135))))

private theorem mean10_136 : core data10 dataPacked10 136 = true :=
  numericU136 Numeric.ok_10_136_a4 Numeric.ok_10_136_a3 Numeric.ok_10_136_a2 Numeric.ok_10_136_b4 Numeric.ok_10_136_b3 Numeric.ok_10_136_b2
private theorem mean10_137 : core data10 dataPacked10 137 = true :=
  numericU137 Numeric.ok_10_137_a4 Numeric.ok_10_137_a3 Numeric.ok_10_137_a2 Numeric.ok_10_137_b4 Numeric.ok_10_137_b3 Numeric.ok_10_137_b2
private theorem mean10_138 : core data10 dataPacked10 138 = true :=
  numericU138 Numeric.ok_10_138_a4 Numeric.ok_10_138_a3 Numeric.ok_10_138_a2 Numeric.ok_10_138_b4 Numeric.ok_10_138_b3 Numeric.ok_10_138_b2
private theorem mean10_139 : core data10 dataPacked10 139 = true :=
  numericU139 Numeric.ok_10_139_a4 Numeric.ok_10_139_a3 Numeric.ok_10_139_a2 Numeric.ok_10_139_b4 Numeric.ok_10_139_b3 Numeric.ok_10_139_b2
private theorem mean10_140 : core data10 dataPacked10 140 = true :=
  numericU140 Numeric.ok_10_140_a4 Numeric.ok_10_140_a3 Numeric.ok_10_140_a2 Numeric.ok_10_140_b4 Numeric.ok_10_140_b3 Numeric.ok_10_140_b2
private theorem mean10_141 : core data10 dataPacked10 141 = true :=
  numericU141 Numeric.ok_10_141_a4 Numeric.ok_10_141_a3 Numeric.ok_10_141_a2 Numeric.ok_10_141_b4 Numeric.ok_10_141_b3 Numeric.ok_10_141_b2
private theorem mean10_142 : core data10 dataPacked10 142 = true :=
  numericU142 Numeric.ok_10_142_a4 Numeric.ok_10_142_a3 Numeric.ok_10_142_a2 Numeric.ok_10_142_b4 Numeric.ok_10_142_b3 Numeric.ok_10_142_b2
private theorem mean10_143 : core data10 dataPacked10 143 = true :=
  numericU143 Numeric.ok_10_143_a4 Numeric.ok_10_143_a3 Numeric.ok_10_143_a2 Numeric.ok_10_143_b4 Numeric.ok_10_143_b3 Numeric.ok_10_143_b2

theorem spanE10V136 : Segment data10 dataPacked10 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean10_136)
  (single mean10_137))
  (join 138 1 1
  (single mean10_138)
  (single mean10_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean10_140)
  (single mean10_141))
  (join 142 1 1
  (single mean10_142)
  (single mean10_143))))

private theorem mean10_144 : core data10 dataPacked10 144 = true :=
  numericU144 Numeric.ok_10_144_a4 Numeric.ok_10_144_a3 Numeric.ok_10_144_a2 Numeric.ok_10_144_b4 Numeric.ok_10_144_b3 Numeric.ok_10_144_b2
private theorem mean10_145 : core data10 dataPacked10 145 = true :=
  numericU145 Numeric.ok_10_145_a4 Numeric.ok_10_145_a3 Numeric.ok_10_145_a2 Numeric.ok_10_145_b4 Numeric.ok_10_145_b3 Numeric.ok_10_145_b2
private theorem mean10_146 : core data10 dataPacked10 146 = true :=
  numericU146 Numeric.ok_10_146_a4 Numeric.ok_10_146_a3 Numeric.ok_10_146_a2 Numeric.ok_10_146_b4 Numeric.ok_10_146_b3 Numeric.ok_10_146_b2
private theorem mean10_147 : core data10 dataPacked10 147 = true :=
  numericU147 Numeric.ok_10_147_a4 Numeric.ok_10_147_a3 Numeric.ok_10_147_a2 Numeric.ok_10_147_b4 Numeric.ok_10_147_b3 Numeric.ok_10_147_b2
private theorem mean10_148 : core data10 dataPacked10 148 = true :=
  numericU148 Numeric.ok_10_148_a4 Numeric.ok_10_148_a3 Numeric.ok_10_148_a2 Numeric.ok_10_148_b4 Numeric.ok_10_148_b3 Numeric.ok_10_148_b2
private theorem mean10_149 : core data10 dataPacked10 149 = true :=
  numericU149 Numeric.ok_10_149_a4 Numeric.ok_10_149_a3 Numeric.ok_10_149_a2 Numeric.ok_10_149_b4 Numeric.ok_10_149_b3 Numeric.ok_10_149_b2
private theorem mean10_150 : core data10 dataPacked10 150 = true :=
  numericU150 Numeric.ok_10_150_a4 Numeric.ok_10_150_a3 Numeric.ok_10_150_a2 Numeric.ok_10_150_b4 Numeric.ok_10_150_b3 Numeric.ok_10_150_b2
private theorem mean10_151 : core data10 dataPacked10 151 = true :=
  numericU151 Numeric.ok_10_151_a4 Numeric.ok_10_151_a3 Numeric.ok_10_151_a2 Numeric.ok_10_151_b4 Numeric.ok_10_151_b3 Numeric.ok_10_151_b2

theorem spanE10V144 : Segment data10 dataPacked10 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean10_144)
  (single mean10_145))
  (join 146 1 1
  (single mean10_146)
  (single mean10_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean10_148)
  (single mean10_149))
  (join 150 1 1
  (single mean10_150)
  (single mean10_151))))

private theorem mean10_152 : core data10 dataPacked10 152 = true :=
  numericU152 Numeric.ok_10_152_a4 Numeric.ok_10_152_a3 Numeric.ok_10_152_a2 Numeric.ok_10_152_b4 Numeric.ok_10_152_b3 Numeric.ok_10_152_b2
private theorem mean10_153 : core data10 dataPacked10 153 = true :=
  numericU153 Numeric.ok_10_153_a4 Numeric.ok_10_153_a3 Numeric.ok_10_153_a2 Numeric.ok_10_153_b4 Numeric.ok_10_153_b3 Numeric.ok_10_153_b2
private theorem mean10_154 : core data10 dataPacked10 154 = true :=
  numericU154 Numeric.ok_10_154_a4 Numeric.ok_10_154_a3 Numeric.ok_10_154_a2 Numeric.ok_10_154_b4 Numeric.ok_10_154_b3 Numeric.ok_10_154_b2
private theorem mean10_155 : core data10 dataPacked10 155 = true :=
  numericU155 Numeric.ok_10_155_a4 Numeric.ok_10_155_a3 Numeric.ok_10_155_a2 Numeric.ok_10_155_b4 Numeric.ok_10_155_b3 Numeric.ok_10_155_b2
private theorem mean10_156 : core data10 dataPacked10 156 = true :=
  numericU156 Numeric.ok_10_156_a4 Numeric.ok_10_156_a3 Numeric.ok_10_156_a2 Numeric.ok_10_156_b4 Numeric.ok_10_156_b3 Numeric.ok_10_156_b2
private theorem mean10_157 : core data10 dataPacked10 157 = true :=
  numericU157 Numeric.ok_10_157_a4 Numeric.ok_10_157_a3 Numeric.ok_10_157_a2 Numeric.ok_10_157_b4 Numeric.ok_10_157_b3 Numeric.ok_10_157_b2
private theorem mean10_158 : core data10 dataPacked10 158 = true :=
  numericU158 Numeric.ok_10_158_a4 Numeric.ok_10_158_a3 Numeric.ok_10_158_a2 Numeric.ok_10_158_b4 Numeric.ok_10_158_b3 Numeric.ok_10_158_b2
private theorem mean10_159 : core data10 dataPacked10 159 = true :=
  numericU159 Numeric.ok_10_159_a4 Numeric.ok_10_159_a3 Numeric.ok_10_159_a2 Numeric.ok_10_159_b4 Numeric.ok_10_159_b3 Numeric.ok_10_159_b2

theorem spanE10V152 : Segment data10 dataPacked10 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean10_152)
  (single mean10_153))
  (join 154 1 1
  (single mean10_154)
  (single mean10_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean10_156)
  (single mean10_157))
  (join 158 1 1
  (single mean10_158)
  (single mean10_159))))

private theorem mean10_160 : core data10 dataPacked10 160 = true :=
  numericU160 Numeric.ok_10_160_a4 Numeric.ok_10_160_a3 Numeric.ok_10_160_a2 Numeric.ok_10_160_b4 Numeric.ok_10_160_b3 Numeric.ok_10_160_b2
private theorem mean10_161 : core data10 dataPacked10 161 = true :=
  numericU161 Numeric.ok_10_161_a4 Numeric.ok_10_161_a3 Numeric.ok_10_161_a2 Numeric.ok_10_161_b4 Numeric.ok_10_161_b3 Numeric.ok_10_161_b2
private theorem mean10_162 : core data10 dataPacked10 162 = true :=
  numericU162 Numeric.ok_10_162_a4 Numeric.ok_10_162_a3 Numeric.ok_10_162_a2 Numeric.ok_10_162_b4 Numeric.ok_10_162_b3 Numeric.ok_10_162_b2
private theorem mean10_163 : core data10 dataPacked10 163 = true :=
  numericU163 Numeric.ok_10_163_a4 Numeric.ok_10_163_a3 Numeric.ok_10_163_a2 Numeric.ok_10_163_b4 Numeric.ok_10_163_b3 Numeric.ok_10_163_b2
private theorem mean10_164 : core data10 dataPacked10 164 = true :=
  numericU164 Numeric.ok_10_164_a4 Numeric.ok_10_164_a3 Numeric.ok_10_164_a2 Numeric.ok_10_164_b4 Numeric.ok_10_164_b3 Numeric.ok_10_164_b2
private theorem mean10_165 : core data10 dataPacked10 165 = true :=
  numericU165 Numeric.ok_10_165_a4 Numeric.ok_10_165_a3 Numeric.ok_10_165_a2 Numeric.ok_10_165_b4 Numeric.ok_10_165_b3 Numeric.ok_10_165_b2
private theorem mean10_166 : core data10 dataPacked10 166 = true :=
  numericU166 Numeric.ok_10_166_a4 Numeric.ok_10_166_a3 Numeric.ok_10_166_a2 Numeric.ok_10_166_b4 Numeric.ok_10_166_b3 Numeric.ok_10_166_b2
private theorem mean10_167 : core data10 dataPacked10 167 = true :=
  numericU167 Numeric.ok_10_167_a4 Numeric.ok_10_167_a3 Numeric.ok_10_167_a2 Numeric.ok_10_167_b4 Numeric.ok_10_167_b3 Numeric.ok_10_167_b2

theorem spanE10V160 : Segment data10 dataPacked10 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean10_160)
  (single mean10_161))
  (join 162 1 1
  (single mean10_162)
  (single mean10_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean10_164)
  (single mean10_165))
  (join 166 1 1
  (single mean10_166)
  (single mean10_167))))

private theorem mean10_168 : core data10 dataPacked10 168 = true :=
  numericU168 Numeric.ok_10_168_a4 Numeric.ok_10_168_a3 Numeric.ok_10_168_a2 Numeric.ok_10_168_b4 Numeric.ok_10_168_b3 Numeric.ok_10_168_b2
private theorem mean10_169 : core data10 dataPacked10 169 = true :=
  numericU169 Numeric.ok_10_169_a4 Numeric.ok_10_169_a3 Numeric.ok_10_169_a2 Numeric.ok_10_169_b4 Numeric.ok_10_169_b3 Numeric.ok_10_169_b2
private theorem mean10_170 : core data10 dataPacked10 170 = true :=
  numericU170 Numeric.ok_10_170_a4 Numeric.ok_10_170_a3 Numeric.ok_10_170_a2 Numeric.ok_10_170_b4 Numeric.ok_10_170_b3 Numeric.ok_10_170_b2
private theorem mean10_171 : core data10 dataPacked10 171 = true :=
  numericU171 Numeric.ok_10_171_a4 Numeric.ok_10_171_a3 Numeric.ok_10_171_a2 Numeric.ok_10_171_b4 Numeric.ok_10_171_b3 Numeric.ok_10_171_b2
private theorem mean10_172 : core data10 dataPacked10 172 = true :=
  numericU172 Numeric.ok_10_172_a4 Numeric.ok_10_172_a3 Numeric.ok_10_172_a2 Numeric.ok_10_172_b4 Numeric.ok_10_172_b3 Numeric.ok_10_172_b2
private theorem mean10_173 : core data10 dataPacked10 173 = true :=
  numericU173 Numeric.ok_10_173_a4 Numeric.ok_10_173_a3 Numeric.ok_10_173_a2 Numeric.ok_10_173_b4 Numeric.ok_10_173_b3 Numeric.ok_10_173_b2
private theorem mean10_174 : core data10 dataPacked10 174 = true :=
  numericU174 Numeric.ok_10_174_a4 Numeric.ok_10_174_a3 Numeric.ok_10_174_a2 Numeric.ok_10_174_b4 Numeric.ok_10_174_b3 Numeric.ok_10_174_b2
private theorem mean10_175 : core data10 dataPacked10 175 = true :=
  numericU175 Numeric.ok_10_175_a4 Numeric.ok_10_175_a3 Numeric.ok_10_175_a2 Numeric.ok_10_175_b4 Numeric.ok_10_175_b3 Numeric.ok_10_175_b2

theorem spanE10V168 : Segment data10 dataPacked10 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean10_168)
  (single mean10_169))
  (join 170 1 1
  (single mean10_170)
  (single mean10_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean10_172)
  (single mean10_173))
  (join 174 1 1
  (single mean10_174)
  (single mean10_175))))

private theorem mean10_176 : core data10 dataPacked10 176 = true :=
  numericU176 Numeric.ok_10_176_a4 Numeric.ok_10_176_a3 Numeric.ok_10_176_a2 Numeric.ok_10_176_b4 Numeric.ok_10_176_b3 Numeric.ok_10_176_b2
private theorem mean10_177 : core data10 dataPacked10 177 = true :=
  numericU177 Numeric.ok_10_177_a4 Numeric.ok_10_177_a3 Numeric.ok_10_177_a2 Numeric.ok_10_177_b4 Numeric.ok_10_177_b3 Numeric.ok_10_177_b2
private theorem mean10_178 : core data10 dataPacked10 178 = true :=
  numericU178 Numeric.ok_10_178_a4 Numeric.ok_10_178_a3 Numeric.ok_10_178_a2 Numeric.ok_10_178_b4 Numeric.ok_10_178_b3 Numeric.ok_10_178_b2
private theorem mean10_179 : core data10 dataPacked10 179 = true :=
  numericU179 Numeric.ok_10_179_a4 Numeric.ok_10_179_a3 Numeric.ok_10_179_a2 Numeric.ok_10_179_b4 Numeric.ok_10_179_b3 Numeric.ok_10_179_b2
private theorem mean10_180 : core data10 dataPacked10 180 = true :=
  numericU180 Numeric.ok_10_180_a4 Numeric.ok_10_180_a3 Numeric.ok_10_180_a2 Numeric.ok_10_180_b4 Numeric.ok_10_180_b3 Numeric.ok_10_180_b2
private theorem mean10_181 : core data10 dataPacked10 181 = true :=
  numericU181 Numeric.ok_10_181_a4 Numeric.ok_10_181_a3 Numeric.ok_10_181_a2 Numeric.ok_10_181_b4 Numeric.ok_10_181_b3 Numeric.ok_10_181_b2
private theorem mean10_182 : core data10 dataPacked10 182 = true :=
  numericU182 Numeric.ok_10_182_a4 Numeric.ok_10_182_a3 Numeric.ok_10_182_a2 Numeric.ok_10_182_b4 Numeric.ok_10_182_b3 Numeric.ok_10_182_b2
private theorem mean10_183 : core data10 dataPacked10 183 = true :=
  numericU183 Numeric.ok_10_183_a4 Numeric.ok_10_183_a3 Numeric.ok_10_183_a2 Numeric.ok_10_183_b4 Numeric.ok_10_183_b3 Numeric.ok_10_183_b2

theorem spanE10V176 : Segment data10 dataPacked10 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean10_176)
  (single mean10_177))
  (join 178 1 1
  (single mean10_178)
  (single mean10_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean10_180)
  (single mean10_181))
  (join 182 1 1
  (single mean10_182)
  (single mean10_183))))

private theorem mean10_184 : core data10 dataPacked10 184 = true :=
  numericU184 Numeric.ok_10_184_a4 Numeric.ok_10_184_a3 Numeric.ok_10_184_a2 Numeric.ok_10_184_b4 Numeric.ok_10_184_b3 Numeric.ok_10_184_b2
private theorem mean10_185 : core data10 dataPacked10 185 = true :=
  numericU185 Numeric.ok_10_185_a4 Numeric.ok_10_185_a3 Numeric.ok_10_185_a2 Numeric.ok_10_185_b4 Numeric.ok_10_185_b3 Numeric.ok_10_185_b2
private theorem mean10_186 : core data10 dataPacked10 186 = true :=
  numericU186 Numeric.ok_10_186_a4 Numeric.ok_10_186_a3 Numeric.ok_10_186_a2 Numeric.ok_10_186_b4 Numeric.ok_10_186_b3 Numeric.ok_10_186_b2
private theorem mean10_187 : core data10 dataPacked10 187 = true :=
  numericU187 Numeric.ok_10_187_a4 Numeric.ok_10_187_a3 Numeric.ok_10_187_a2 Numeric.ok_10_187_b4 Numeric.ok_10_187_b3 Numeric.ok_10_187_b2
private theorem mean10_188 : core data10 dataPacked10 188 = true :=
  numericU188 Numeric.ok_10_188_a4 Numeric.ok_10_188_a3 Numeric.ok_10_188_a2 Numeric.ok_10_188_b4 Numeric.ok_10_188_b3 Numeric.ok_10_188_b2
private theorem mean10_189 : core data10 dataPacked10 189 = true :=
  numericU189 Numeric.ok_10_189_a4 Numeric.ok_10_189_a3 Numeric.ok_10_189_a2 Numeric.ok_10_189_b4 Numeric.ok_10_189_b3 Numeric.ok_10_189_b2
private theorem mean10_190 : core data10 dataPacked10 190 = true :=
  numericU190 Numeric.ok_10_190_a4 Numeric.ok_10_190_a3 Numeric.ok_10_190_a2 Numeric.ok_10_190_b4 Numeric.ok_10_190_b3 Numeric.ok_10_190_b2
private theorem mean10_191 : core data10 dataPacked10 191 = true :=
  numericU191 Numeric.ok_10_191_a4 Numeric.ok_10_191_a3 Numeric.ok_10_191_a2 Numeric.ok_10_191_b4 Numeric.ok_10_191_b3 Numeric.ok_10_191_b2

theorem spanE10V184 : Segment data10 dataPacked10 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean10_184)
  (single mean10_185))
  (join 186 1 1
  (single mean10_186)
  (single mean10_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean10_188)
  (single mean10_189))
  (join 190 1 1
  (single mean10_190)
  (single mean10_191))))

private theorem mean10_192 : core data10 dataPacked10 192 = true :=
  numericU192 Numeric.ok_10_192_a4 Numeric.ok_10_192_a3 Numeric.ok_10_192_a2 Numeric.ok_10_192_b4 Numeric.ok_10_192_b3 Numeric.ok_10_192_b2
private theorem mean10_193 : core data10 dataPacked10 193 = true :=
  numericU193 Numeric.ok_10_193_a4 Numeric.ok_10_193_a3 Numeric.ok_10_193_a2 Numeric.ok_10_193_b4 Numeric.ok_10_193_b3 Numeric.ok_10_193_b2
private theorem mean10_194 : core data10 dataPacked10 194 = true :=
  numericU194 Numeric.ok_10_194_a4 Numeric.ok_10_194_a3 Numeric.ok_10_194_a2 Numeric.ok_10_194_b4 Numeric.ok_10_194_b3 Numeric.ok_10_194_b2
private theorem mean10_195 : core data10 dataPacked10 195 = true :=
  numericU195 Numeric.ok_10_195_a4 Numeric.ok_10_195_a3 Numeric.ok_10_195_a2 Numeric.ok_10_195_b4 Numeric.ok_10_195_b3 Numeric.ok_10_195_b2
private theorem mean10_196 : core data10 dataPacked10 196 = true :=
  numericU196 Numeric.ok_10_196_a4 Numeric.ok_10_196_a3 Numeric.ok_10_196_a2 Numeric.ok_10_196_b4 Numeric.ok_10_196_b3 Numeric.ok_10_196_b2
private theorem mean10_197 : core data10 dataPacked10 197 = true :=
  numericU197 Numeric.ok_10_197_a4 Numeric.ok_10_197_a3 Numeric.ok_10_197_a2 Numeric.ok_10_197_b4 Numeric.ok_10_197_b3 Numeric.ok_10_197_b2
private theorem mean10_198 : core data10 dataPacked10 198 = true :=
  numericU198 Numeric.ok_10_198_a4 Numeric.ok_10_198_a3 Numeric.ok_10_198_a2 Numeric.ok_10_198_b4 Numeric.ok_10_198_b3 Numeric.ok_10_198_b2
private theorem mean10_199 : core data10 dataPacked10 199 = true :=
  numericU199 Numeric.ok_10_199_a4 Numeric.ok_10_199_a3 Numeric.ok_10_199_a2 Numeric.ok_10_199_b4 Numeric.ok_10_199_b3 Numeric.ok_10_199_b2

theorem spanE10V192 : Segment data10 dataPacked10 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean10_192)
  (single mean10_193))
  (join 194 1 1
  (single mean10_194)
  (single mean10_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean10_196)
  (single mean10_197))
  (join 198 1 1
  (single mean10_198)
  (single mean10_199))))

private theorem mean10_200 : core data10 dataPacked10 200 = true :=
  numericU200 Numeric.ok_10_200_a4 Numeric.ok_10_200_a3 Numeric.ok_10_200_b4 Numeric.ok_10_200_b3
private theorem mean10_201 : core data10 dataPacked10 201 = true :=
  numericU201 Numeric.ok_10_201_a4 Numeric.ok_10_201_a3 Numeric.ok_10_201_b4 Numeric.ok_10_201_b3
private theorem mean10_202 : core data10 dataPacked10 202 = true :=
  numericU202 Numeric.ok_10_202_a4 Numeric.ok_10_202_a3 Numeric.ok_10_202_b4 Numeric.ok_10_202_b3
private theorem mean10_203 : core data10 dataPacked10 203 = true :=
  numericU203 Numeric.ok_10_203_a4 Numeric.ok_10_203_a3 Numeric.ok_10_203_b4 Numeric.ok_10_203_b3
private theorem mean10_204 : core data10 dataPacked10 204 = true :=
  numericU204 Numeric.ok_10_204_a4 Numeric.ok_10_204_a3 Numeric.ok_10_204_b4 Numeric.ok_10_204_b3
private theorem mean10_205 : core data10 dataPacked10 205 = true :=
  numericU205 Numeric.ok_10_205_a4 Numeric.ok_10_205_a3 Numeric.ok_10_205_b4 Numeric.ok_10_205_b3
private theorem mean10_206 : core data10 dataPacked10 206 = true :=
  numericU206 Numeric.ok_10_206_a4 Numeric.ok_10_206_a3 Numeric.ok_10_206_b4 Numeric.ok_10_206_b3
private theorem mean10_207 : core data10 dataPacked10 207 = true :=
  numericU207 Numeric.ok_10_207_a4 Numeric.ok_10_207_a3 Numeric.ok_10_207_b4 Numeric.ok_10_207_b3

theorem spanE10V200 : Segment data10 dataPacked10 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean10_200)
  (single mean10_201))
  (join 202 1 1
  (single mean10_202)
  (single mean10_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean10_204)
  (single mean10_205))
  (join 206 1 1
  (single mean10_206)
  (single mean10_207))))

private theorem mean10_208 : core data10 dataPacked10 208 = true :=
  numericU208 Numeric.ok_10_208_a4 Numeric.ok_10_208_a3 Numeric.ok_10_208_b4 Numeric.ok_10_208_b3
private theorem mean10_209 : core data10 dataPacked10 209 = true :=
  numericU209 Numeric.ok_10_209_a4 Numeric.ok_10_209_a3 Numeric.ok_10_209_b4 Numeric.ok_10_209_b3
private theorem mean10_210 : core data10 dataPacked10 210 = true :=
  numericU210 Numeric.ok_10_210_a4 Numeric.ok_10_210_a3 Numeric.ok_10_210_b4 Numeric.ok_10_210_b3
private theorem mean10_211 : core data10 dataPacked10 211 = true :=
  numericU211 Numeric.ok_10_211_a4 Numeric.ok_10_211_a3 Numeric.ok_10_211_b4 Numeric.ok_10_211_b3
private theorem mean10_212 : core data10 dataPacked10 212 = true :=
  numericU212 Numeric.ok_10_212_a4 Numeric.ok_10_212_a3 Numeric.ok_10_212_b4 Numeric.ok_10_212_b3
private theorem mean10_213 : core data10 dataPacked10 213 = true :=
  numericU213 Numeric.ok_10_213_a4 Numeric.ok_10_213_a3 Numeric.ok_10_213_b4 Numeric.ok_10_213_b3
private theorem mean10_214 : core data10 dataPacked10 214 = true :=
  numericU214 Numeric.ok_10_214_a4 Numeric.ok_10_214_a3 Numeric.ok_10_214_b4 Numeric.ok_10_214_b3
private theorem mean10_215 : core data10 dataPacked10 215 = true :=
  numericU215 Numeric.ok_10_215_a4 Numeric.ok_10_215_a3 Numeric.ok_10_215_b4 Numeric.ok_10_215_b3

theorem spanE10V208 : Segment data10 dataPacked10 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean10_208)
  (single mean10_209))
  (join 210 1 1
  (single mean10_210)
  (single mean10_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean10_212)
  (single mean10_213))
  (join 214 1 1
  (single mean10_214)
  (single mean10_215))))

private theorem mean10_216 : core data10 dataPacked10 216 = true :=
  numericU216 Numeric.ok_10_216_a4 Numeric.ok_10_216_a3 Numeric.ok_10_216_b4 Numeric.ok_10_216_b3
private theorem mean10_217 : core data10 dataPacked10 217 = true :=
  numericU217 Numeric.ok_10_217_a4 Numeric.ok_10_217_a3 Numeric.ok_10_217_b4 Numeric.ok_10_217_b3
private theorem mean10_218 : core data10 dataPacked10 218 = true :=
  numericU218 Numeric.ok_10_218_a4 Numeric.ok_10_218_a3 Numeric.ok_10_218_b4 Numeric.ok_10_218_b3
private theorem mean10_219 : core data10 dataPacked10 219 = true :=
  numericU219 Numeric.ok_10_219_a4 Numeric.ok_10_219_a3 Numeric.ok_10_219_b4 Numeric.ok_10_219_b3
private theorem mean10_220 : core data10 dataPacked10 220 = true :=
  numericU220 Numeric.ok_10_220_a4 Numeric.ok_10_220_a3 Numeric.ok_10_220_b4 Numeric.ok_10_220_b3
private theorem mean10_221 : core data10 dataPacked10 221 = true :=
  numericU221 Numeric.ok_10_221_a4 Numeric.ok_10_221_a3 Numeric.ok_10_221_b4 Numeric.ok_10_221_b3
private theorem mean10_222 : core data10 dataPacked10 222 = true :=
  numericU222 Numeric.ok_10_222_a4 Numeric.ok_10_222_a3 Numeric.ok_10_222_b4 Numeric.ok_10_222_b3
private theorem mean10_223 : core data10 dataPacked10 223 = true :=
  numericU223 Numeric.ok_10_223_a4 Numeric.ok_10_223_a3 Numeric.ok_10_223_b4 Numeric.ok_10_223_b3

theorem spanE10V216 : Segment data10 dataPacked10 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean10_216)
  (single mean10_217))
  (join 218 1 1
  (single mean10_218)
  (single mean10_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean10_220)
  (single mean10_221))
  (join 222 1 1
  (single mean10_222)
  (single mean10_223))))

private theorem mean10_224 : core data10 dataPacked10 224 = true :=
  numericU224 Numeric.ok_10_224_a4 Numeric.ok_10_224_a3 Numeric.ok_10_224_b4 Numeric.ok_10_224_b3
private theorem mean10_225 : core data10 dataPacked10 225 = true :=
  numericU225 Numeric.ok_10_225_a4 Numeric.ok_10_225_a3 Numeric.ok_10_225_b4 Numeric.ok_10_225_b3
private theorem mean10_226 : core data10 dataPacked10 226 = true :=
  numericU226 Numeric.ok_10_226_a4 Numeric.ok_10_226_a3 Numeric.ok_10_226_b4 Numeric.ok_10_226_b3
private theorem mean10_227 : core data10 dataPacked10 227 = true :=
  numericU227 Numeric.ok_10_227_a4 Numeric.ok_10_227_a3 Numeric.ok_10_227_b4 Numeric.ok_10_227_b3
private theorem mean10_228 : core data10 dataPacked10 228 = true :=
  numericU228 Numeric.ok_10_228_a4 Numeric.ok_10_228_a3 Numeric.ok_10_228_b4 Numeric.ok_10_228_b3
private theorem mean10_229 : core data10 dataPacked10 229 = true :=
  numericU229 Numeric.ok_10_229_a4 Numeric.ok_10_229_a3 Numeric.ok_10_229_b4 Numeric.ok_10_229_b3
private theorem mean10_230 : core data10 dataPacked10 230 = true :=
  numericU230 Numeric.ok_10_230_a4 Numeric.ok_10_230_a3 Numeric.ok_10_230_b4 Numeric.ok_10_230_b3
private theorem mean10_231 : core data10 dataPacked10 231 = true :=
  numericU231 Numeric.ok_10_231_a4 Numeric.ok_10_231_a3 Numeric.ok_10_231_b4 Numeric.ok_10_231_b3

theorem spanE10V224 : Segment data10 dataPacked10 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean10_224)
  (single mean10_225))
  (join 226 1 1
  (single mean10_226)
  (single mean10_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean10_228)
  (single mean10_229))
  (join 230 1 1
  (single mean10_230)
  (single mean10_231))))

private theorem mean10_232 : core data10 dataPacked10 232 = true :=
  numericU232 Numeric.ok_10_232_a4 Numeric.ok_10_232_a3 Numeric.ok_10_232_b4 Numeric.ok_10_232_b3
private theorem mean10_233 : core data10 dataPacked10 233 = true :=
  numericU233 Numeric.ok_10_233_a4 Numeric.ok_10_233_a3 Numeric.ok_10_233_b4 Numeric.ok_10_233_b3
private theorem mean10_234 : core data10 dataPacked10 234 = true :=
  numericU234 Numeric.ok_10_234_a4 Numeric.ok_10_234_a3 Numeric.ok_10_234_b4 Numeric.ok_10_234_b3
private theorem mean10_235 : core data10 dataPacked10 235 = true :=
  numericU235 Numeric.ok_10_235_a4 Numeric.ok_10_235_a3 Numeric.ok_10_235_b4 Numeric.ok_10_235_b3
private theorem mean10_236 : core data10 dataPacked10 236 = true :=
  numericU236 Numeric.ok_10_236_a4 Numeric.ok_10_236_a3 Numeric.ok_10_236_b4 Numeric.ok_10_236_b3
private theorem mean10_237 : core data10 dataPacked10 237 = true :=
  numericU237 Numeric.ok_10_237_a4 Numeric.ok_10_237_a3 Numeric.ok_10_237_b4 Numeric.ok_10_237_b3
private theorem mean10_238 : core data10 dataPacked10 238 = true :=
  numericU238 Numeric.ok_10_238_a4 Numeric.ok_10_238_a3 Numeric.ok_10_238_b4 Numeric.ok_10_238_b3
private theorem mean10_239 : core data10 dataPacked10 239 = true :=
  numericU239 Numeric.ok_10_239_a4 Numeric.ok_10_239_a3 Numeric.ok_10_239_b4 Numeric.ok_10_239_b3

theorem spanE10V232 : Segment data10 dataPacked10 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean10_232)
  (single mean10_233))
  (join 234 1 1
  (single mean10_234)
  (single mean10_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean10_236)
  (single mean10_237))
  (join 238 1 1
  (single mean10_238)
  (single mean10_239))))

private theorem mean10_240 : core data10 dataPacked10 240 = true :=
  numericU240 Numeric.ok_10_240_a4 Numeric.ok_10_240_a3 Numeric.ok_10_240_b4 Numeric.ok_10_240_b3
private theorem mean10_241 : core data10 dataPacked10 241 = true :=
  numericU241 Numeric.ok_10_241_a4 Numeric.ok_10_241_a3 Numeric.ok_10_241_b4 Numeric.ok_10_241_b3
private theorem mean10_242 : core data10 dataPacked10 242 = true :=
  numericU242 Numeric.ok_10_242_a4 Numeric.ok_10_242_a3 Numeric.ok_10_242_b4 Numeric.ok_10_242_b3
private theorem mean10_243 : core data10 dataPacked10 243 = true :=
  numericU243 Numeric.ok_10_243_a4 Numeric.ok_10_243_a3 Numeric.ok_10_243_b4 Numeric.ok_10_243_b3
private theorem mean10_244 : core data10 dataPacked10 244 = true :=
  numericU244 Numeric.ok_10_244_a4 Numeric.ok_10_244_a3 Numeric.ok_10_244_b4 Numeric.ok_10_244_b3
private theorem mean10_245 : core data10 dataPacked10 245 = true :=
  numericU245 Numeric.ok_10_245_a4 Numeric.ok_10_245_a3 Numeric.ok_10_245_b4 Numeric.ok_10_245_b3
private theorem mean10_246 : core data10 dataPacked10 246 = true :=
  numericU246 Numeric.ok_10_246_a4 Numeric.ok_10_246_a3 Numeric.ok_10_246_b4 Numeric.ok_10_246_b3
private theorem mean10_247 : core data10 dataPacked10 247 = true :=
  numericU247 Numeric.ok_10_247_a4 Numeric.ok_10_247_a3 Numeric.ok_10_247_b4 Numeric.ok_10_247_b3

theorem spanE10V240 : Segment data10 dataPacked10 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean10_240)
  (single mean10_241))
  (join 242 1 1
  (single mean10_242)
  (single mean10_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean10_244)
  (single mean10_245))
  (join 246 1 1
  (single mean10_246)
  (single mean10_247))))

private theorem mean10_248 : core data10 dataPacked10 248 = true :=
  numericU248 Numeric.ok_10_248_a4 Numeric.ok_10_248_a3 Numeric.ok_10_248_b4 Numeric.ok_10_248_b3
private theorem mean10_249 : core data10 dataPacked10 249 = true :=
  numericU249 Numeric.ok_10_249_a4 Numeric.ok_10_249_a3 Numeric.ok_10_249_b4 Numeric.ok_10_249_b3
private theorem mean10_250 : core data10 dataPacked10 250 = true :=
  numericU250 Numeric.ok_10_250_a4 Numeric.ok_10_250_a3 Numeric.ok_10_250_b4 Numeric.ok_10_250_b3
private theorem mean10_251 : core data10 dataPacked10 251 = true :=
  numericU251 Numeric.ok_10_251_a4 Numeric.ok_10_251_a3 Numeric.ok_10_251_b4 Numeric.ok_10_251_b3
private theorem mean10_252 : core data10 dataPacked10 252 = true :=
  numericU252 Numeric.ok_10_252_a4 Numeric.ok_10_252_a3 Numeric.ok_10_252_b4 Numeric.ok_10_252_b3
private theorem mean10_253 : core data10 dataPacked10 253 = true :=
  numericU253 Numeric.ok_10_253_a4 Numeric.ok_10_253_a3 Numeric.ok_10_253_b4 Numeric.ok_10_253_b3
private theorem mean10_254 : core data10 dataPacked10 254 = true :=
  numericU254 Numeric.ok_10_254_a4 Numeric.ok_10_254_a3 Numeric.ok_10_254_b4 Numeric.ok_10_254_b3
private theorem mean10_255 : core data10 dataPacked10 255 = true :=
  numericU255 Numeric.ok_10_255_a4 Numeric.ok_10_255_a3 Numeric.ok_10_255_b4 Numeric.ok_10_255_b3

theorem spanE10V248 : Segment data10 dataPacked10 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean10_248)
  (single mean10_249))
  (join 250 1 1
  (single mean10_250)
  (single mean10_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean10_252)
  (single mean10_253))
  (join 254 1 1
  (single mean10_254)
  (single mean10_255))))

private theorem mean10_256 : core data10 dataPacked10 256 = true :=
  numericU256 Numeric.ok_10_256_a4 Numeric.ok_10_256_a3 Numeric.ok_10_256_b4 Numeric.ok_10_256_b3
private theorem mean10_257 : core data10 dataPacked10 257 = true :=
  numericU257 Numeric.ok_10_257_a4 Numeric.ok_10_257_a3 Numeric.ok_10_257_b4 Numeric.ok_10_257_b3
private theorem mean10_258 : core data10 dataPacked10 258 = true :=
  numericU258 Numeric.ok_10_258_a4 Numeric.ok_10_258_a3 Numeric.ok_10_258_b4 Numeric.ok_10_258_b3
private theorem mean10_259 : core data10 dataPacked10 259 = true :=
  numericU259 Numeric.ok_10_259_a4 Numeric.ok_10_259_a3 Numeric.ok_10_259_b4 Numeric.ok_10_259_b3
private theorem mean10_260 : core data10 dataPacked10 260 = true :=
  numericU260 Numeric.ok_10_260_a4 Numeric.ok_10_260_a3 Numeric.ok_10_260_b4 Numeric.ok_10_260_b3
private theorem mean10_261 : core data10 dataPacked10 261 = true :=
  numericU261 Numeric.ok_10_261_a4 Numeric.ok_10_261_a3 Numeric.ok_10_261_b4 Numeric.ok_10_261_b3
private theorem mean10_262 : core data10 dataPacked10 262 = true :=
  numericU262 Numeric.ok_10_262_a4 Numeric.ok_10_262_a3 Numeric.ok_10_262_b4 Numeric.ok_10_262_b3
private theorem mean10_263 : core data10 dataPacked10 263 = true :=
  numericU263 Numeric.ok_10_263_a4 Numeric.ok_10_263_a3 Numeric.ok_10_263_b4 Numeric.ok_10_263_b3

theorem spanE10V256 : Segment data10 dataPacked10 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean10_256)
  (single mean10_257))
  (join 258 1 1
  (single mean10_258)
  (single mean10_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean10_260)
  (single mean10_261))
  (join 262 1 1
  (single mean10_262)
  (single mean10_263))))

private theorem mean10_264 : core data10 dataPacked10 264 = true :=
  numericU264 Numeric.ok_10_264_a4 Numeric.ok_10_264_a3 Numeric.ok_10_264_b4 Numeric.ok_10_264_b3
private theorem mean10_265 : core data10 dataPacked10 265 = true :=
  numericU265 Numeric.ok_10_265_a4 Numeric.ok_10_265_a3 Numeric.ok_10_265_b4 Numeric.ok_10_265_b3
private theorem mean10_266 : core data10 dataPacked10 266 = true :=
  numericU266 Numeric.ok_10_266_a4 Numeric.ok_10_266_a3 Numeric.ok_10_266_b4 Numeric.ok_10_266_b3
private theorem mean10_267 : core data10 dataPacked10 267 = true :=
  numericU267 Numeric.ok_10_267_a4 Numeric.ok_10_267_a3 Numeric.ok_10_267_b4 Numeric.ok_10_267_b3
private theorem mean10_268 : core data10 dataPacked10 268 = true :=
  numericU268 Numeric.ok_10_268_a4 Numeric.ok_10_268_a3 Numeric.ok_10_268_b4 Numeric.ok_10_268_b3
private theorem mean10_269 : core data10 dataPacked10 269 = true :=
  numericU269 Numeric.ok_10_269_a4 Numeric.ok_10_269_a3 Numeric.ok_10_269_b4 Numeric.ok_10_269_b3
private theorem mean10_270 : core data10 dataPacked10 270 = true :=
  numericU270 Numeric.ok_10_270_a4 Numeric.ok_10_270_a3 Numeric.ok_10_270_b4 Numeric.ok_10_270_b3
private theorem mean10_271 : core data10 dataPacked10 271 = true :=
  numericU271 Numeric.ok_10_271_a4 Numeric.ok_10_271_a3 Numeric.ok_10_271_b4 Numeric.ok_10_271_b3

theorem spanE10V264 : Segment data10 dataPacked10 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean10_264)
  (single mean10_265))
  (join 266 1 1
  (single mean10_266)
  (single mean10_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean10_268)
  (single mean10_269))
  (join 270 1 1
  (single mean10_270)
  (single mean10_271))))

private theorem mean10_272 : core data10 dataPacked10 272 = true :=
  numericU272 Numeric.ok_10_272_a4 Numeric.ok_10_272_a3 Numeric.ok_10_272_b4 Numeric.ok_10_272_b3
private theorem mean10_273 : core data10 dataPacked10 273 = true :=
  numericU273 Numeric.ok_10_273_a4 Numeric.ok_10_273_a3 Numeric.ok_10_273_b4 Numeric.ok_10_273_b3
private theorem mean10_274 : core data10 dataPacked10 274 = true :=
  numericU274 Numeric.ok_10_274_a4 Numeric.ok_10_274_a3 Numeric.ok_10_274_b4 Numeric.ok_10_274_b3
private theorem mean10_275 : core data10 dataPacked10 275 = true :=
  numericU275 Numeric.ok_10_275_a4 Numeric.ok_10_275_a3 Numeric.ok_10_275_b4 Numeric.ok_10_275_b3
private theorem mean10_276 : core data10 dataPacked10 276 = true :=
  numericU276 Numeric.ok_10_276_a4 Numeric.ok_10_276_a3 Numeric.ok_10_276_b4 Numeric.ok_10_276_b3
private theorem mean10_277 : core data10 dataPacked10 277 = true :=
  numericU277 Numeric.ok_10_277_a4 Numeric.ok_10_277_a3 Numeric.ok_10_277_b4 Numeric.ok_10_277_b3
private theorem mean10_278 : core data10 dataPacked10 278 = true :=
  numericU278 Numeric.ok_10_278_a4 Numeric.ok_10_278_a3 Numeric.ok_10_278_b4 Numeric.ok_10_278_b3
private theorem mean10_279 : core data10 dataPacked10 279 = true :=
  numericU279 Numeric.ok_10_279_a4 Numeric.ok_10_279_a3 Numeric.ok_10_279_b4 Numeric.ok_10_279_b3

theorem spanE10V272 : Segment data10 dataPacked10 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean10_272)
  (single mean10_273))
  (join 274 1 1
  (single mean10_274)
  (single mean10_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean10_276)
  (single mean10_277))
  (join 278 1 1
  (single mean10_278)
  (single mean10_279))))

private theorem mean10_280 : core data10 dataPacked10 280 = true :=
  numericU280 Numeric.ok_10_280_a4 Numeric.ok_10_280_a3 Numeric.ok_10_280_b4 Numeric.ok_10_280_b3
private theorem mean10_281 : core data10 dataPacked10 281 = true :=
  numericU281 Numeric.ok_10_281_a4 Numeric.ok_10_281_a3 Numeric.ok_10_281_b4 Numeric.ok_10_281_b3
private theorem mean10_282 : core data10 dataPacked10 282 = true :=
  numericU282 Numeric.ok_10_282_a4 Numeric.ok_10_282_a3 Numeric.ok_10_282_b4 Numeric.ok_10_282_b3
private theorem mean10_283 : core data10 dataPacked10 283 = true :=
  numericU283 Numeric.ok_10_283_a4 Numeric.ok_10_283_a3 Numeric.ok_10_283_b4 Numeric.ok_10_283_b3
private theorem mean10_284 : core data10 dataPacked10 284 = true :=
  numericU284 Numeric.ok_10_284_a4 Numeric.ok_10_284_a3 Numeric.ok_10_284_b4 Numeric.ok_10_284_b3
private theorem mean10_285 : core data10 dataPacked10 285 = true :=
  numericU285 Numeric.ok_10_285_a4 Numeric.ok_10_285_a3 Numeric.ok_10_285_b4 Numeric.ok_10_285_b3
private theorem mean10_286 : core data10 dataPacked10 286 = true :=
  numericU286 Numeric.ok_10_286_a4 Numeric.ok_10_286_a3 Numeric.ok_10_286_b4 Numeric.ok_10_286_b3
private theorem mean10_287 : core data10 dataPacked10 287 = true :=
  numericU287 Numeric.ok_10_287_a4 Numeric.ok_10_287_a3 Numeric.ok_10_287_b4 Numeric.ok_10_287_b3

theorem spanE10V280 : Segment data10 dataPacked10 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean10_280)
  (single mean10_281))
  (join 282 1 1
  (single mean10_282)
  (single mean10_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean10_284)
  (single mean10_285))
  (join 286 1 1
  (single mean10_286)
  (single mean10_287))))

private theorem mean10_288 : core data10 dataPacked10 288 = true :=
  numericU288 Numeric.ok_10_288_a4 Numeric.ok_10_288_a3 Numeric.ok_10_288_b4 Numeric.ok_10_288_b3
private theorem mean10_289 : core data10 dataPacked10 289 = true :=
  numericU289 Numeric.ok_10_289_a4 Numeric.ok_10_289_a3 Numeric.ok_10_289_b4 Numeric.ok_10_289_b3
private theorem mean10_290 : core data10 dataPacked10 290 = true :=
  numericU290 Numeric.ok_10_290_a4 Numeric.ok_10_290_a3 Numeric.ok_10_290_b4 Numeric.ok_10_290_b3
private theorem mean10_291 : core data10 dataPacked10 291 = true :=
  numericU291 Numeric.ok_10_291_a4 Numeric.ok_10_291_a3 Numeric.ok_10_291_b4 Numeric.ok_10_291_b3
private theorem mean10_292 : core data10 dataPacked10 292 = true :=
  numericU292 Numeric.ok_10_292_a4 Numeric.ok_10_292_a3 Numeric.ok_10_292_b4 Numeric.ok_10_292_b3
private theorem mean10_293 : core data10 dataPacked10 293 = true :=
  numericU293 Numeric.ok_10_293_a4 Numeric.ok_10_293_a3 Numeric.ok_10_293_b4 Numeric.ok_10_293_b3
private theorem mean10_294 : core data10 dataPacked10 294 = true :=
  numericU294 Numeric.ok_10_294_a4 Numeric.ok_10_294_a3 Numeric.ok_10_294_b4 Numeric.ok_10_294_b3
private theorem mean10_295 : core data10 dataPacked10 295 = true :=
  numericU295 Numeric.ok_10_295_a4 Numeric.ok_10_295_a3 Numeric.ok_10_295_b4 Numeric.ok_10_295_b3

theorem spanE10V288 : Segment data10 dataPacked10 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean10_288)
  (single mean10_289))
  (join 290 1 1
  (single mean10_290)
  (single mean10_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean10_292)
  (single mean10_293))
  (join 294 1 1
  (single mean10_294)
  (single mean10_295))))

private theorem mean10_296 : core data10 dataPacked10 296 = true :=
  numericU296 Numeric.ok_10_296_a4 Numeric.ok_10_296_a3 Numeric.ok_10_296_b4 Numeric.ok_10_296_b3
private theorem mean10_297 : core data10 dataPacked10 297 = true :=
  numericU297 Numeric.ok_10_297_a4 Numeric.ok_10_297_a3 Numeric.ok_10_297_b4 Numeric.ok_10_297_b3
private theorem mean10_298 : core data10 dataPacked10 298 = true :=
  numericU298 Numeric.ok_10_298_a4 Numeric.ok_10_298_a3 Numeric.ok_10_298_b4 Numeric.ok_10_298_b3
private theorem mean10_299 : core data10 dataPacked10 299 = true :=
  numericU299 Numeric.ok_10_299_a4 Numeric.ok_10_299_a3 Numeric.ok_10_299_b4 Numeric.ok_10_299_b3
private theorem mean10_300 : core data10 dataPacked10 300 = true :=
  numericU300 Numeric.ok_10_300_a4 Numeric.ok_10_300_b4

theorem spanE10V296 : Segment data10 dataPacked10 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean10_296)
  (single mean10_297))
  (join 298 1 2
  (single mean10_298)
  (join 299 1 1
  (single mean10_299)
  (single mean10_300))))


end Reservations.Exterior.CertKernel.Ultra
