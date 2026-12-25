import Reservations.UltraData20
import Reservations.TestU080
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E20V120
import Reservations.Numeric.E20V128
import Reservations.Numeric.E20V136
import Reservations.Numeric.E20V144
import Reservations.Numeric.E20V152
import Reservations.Numeric.E20V160
import Reservations.Numeric.E20V168
import Reservations.Numeric.E20V176
import Reservations.Numeric.E20V184
import Reservations.Numeric.E20V192
import Reservations.Numeric.E20V200
import Reservations.Numeric.E20V208
import Reservations.Numeric.E20V216
import Reservations.Numeric.E20V224
import Reservations.Numeric.E20V232
import Reservations.Numeric.E20V240

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean20_120 : core data20 dataPacked20 120 = true :=
  numericU120 Numeric.ok_20_120_a4 Numeric.ok_20_120_a3 Numeric.ok_20_120_a2 Numeric.ok_20_120_b4 Numeric.ok_20_120_b3 Numeric.ok_20_120_b2
private theorem mean20_121 : core data20 dataPacked20 121 = true :=
  numericU121 Numeric.ok_20_121_a4 Numeric.ok_20_121_a3 Numeric.ok_20_121_a2 Numeric.ok_20_121_b4 Numeric.ok_20_121_b3 Numeric.ok_20_121_b2
private theorem mean20_122 : core data20 dataPacked20 122 = true :=
  numericU122 Numeric.ok_20_122_a4 Numeric.ok_20_122_a3 Numeric.ok_20_122_a2 Numeric.ok_20_122_b4 Numeric.ok_20_122_b3 Numeric.ok_20_122_b2
private theorem mean20_123 : core data20 dataPacked20 123 = true :=
  numericU123 Numeric.ok_20_123_a4 Numeric.ok_20_123_a3 Numeric.ok_20_123_a2 Numeric.ok_20_123_b4 Numeric.ok_20_123_b3 Numeric.ok_20_123_b2
private theorem mean20_124 : core data20 dataPacked20 124 = true :=
  numericU124 Numeric.ok_20_124_a4 Numeric.ok_20_124_a3 Numeric.ok_20_124_a2 Numeric.ok_20_124_b4 Numeric.ok_20_124_b3 Numeric.ok_20_124_b2
private theorem mean20_125 : core data20 dataPacked20 125 = true :=
  numericU125 Numeric.ok_20_125_a4 Numeric.ok_20_125_a3 Numeric.ok_20_125_a2 Numeric.ok_20_125_b4 Numeric.ok_20_125_b3 Numeric.ok_20_125_b2
private theorem mean20_126 : core data20 dataPacked20 126 = true :=
  numericU126 Numeric.ok_20_126_a4 Numeric.ok_20_126_a3 Numeric.ok_20_126_a2 Numeric.ok_20_126_b4 Numeric.ok_20_126_b3 Numeric.ok_20_126_b2
private theorem mean20_127 : core data20 dataPacked20 127 = true :=
  numericU127 Numeric.ok_20_127_a4 Numeric.ok_20_127_a3 Numeric.ok_20_127_a2 Numeric.ok_20_127_b4 Numeric.ok_20_127_b3 Numeric.ok_20_127_b2

theorem spanE20V120 : Segment data20 dataPacked20 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean20_120)
  (single mean20_121))
  (join 122 1 1
  (single mean20_122)
  (single mean20_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean20_124)
  (single mean20_125))
  (join 126 1 1
  (single mean20_126)
  (single mean20_127))))

private theorem mean20_128 : core data20 dataPacked20 128 = true :=
  numericU128 Numeric.ok_20_128_a4 Numeric.ok_20_128_a3 Numeric.ok_20_128_a2 Numeric.ok_20_128_b4 Numeric.ok_20_128_b3 Numeric.ok_20_128_b2
private theorem mean20_129 : core data20 dataPacked20 129 = true :=
  numericU129 Numeric.ok_20_129_a4 Numeric.ok_20_129_a3 Numeric.ok_20_129_a2 Numeric.ok_20_129_b4 Numeric.ok_20_129_b3 Numeric.ok_20_129_b2
private theorem mean20_130 : core data20 dataPacked20 130 = true :=
  numericU130 Numeric.ok_20_130_a4 Numeric.ok_20_130_a3 Numeric.ok_20_130_a2 Numeric.ok_20_130_b4 Numeric.ok_20_130_b3 Numeric.ok_20_130_b2
private theorem mean20_131 : core data20 dataPacked20 131 = true :=
  numericU131 Numeric.ok_20_131_a4 Numeric.ok_20_131_a3 Numeric.ok_20_131_a2 Numeric.ok_20_131_b4 Numeric.ok_20_131_b3 Numeric.ok_20_131_b2
private theorem mean20_132 : core data20 dataPacked20 132 = true :=
  numericU132 Numeric.ok_20_132_a4 Numeric.ok_20_132_a3 Numeric.ok_20_132_a2 Numeric.ok_20_132_b4 Numeric.ok_20_132_b3 Numeric.ok_20_132_b2
private theorem mean20_133 : core data20 dataPacked20 133 = true :=
  numericU133 Numeric.ok_20_133_a4 Numeric.ok_20_133_a3 Numeric.ok_20_133_a2 Numeric.ok_20_133_b4 Numeric.ok_20_133_b3 Numeric.ok_20_133_b2
private theorem mean20_134 : core data20 dataPacked20 134 = true :=
  numericU134 Numeric.ok_20_134_a4 Numeric.ok_20_134_a3 Numeric.ok_20_134_a2 Numeric.ok_20_134_b4 Numeric.ok_20_134_b3 Numeric.ok_20_134_b2
private theorem mean20_135 : core data20 dataPacked20 135 = true :=
  numericU135 Numeric.ok_20_135_a4 Numeric.ok_20_135_a3 Numeric.ok_20_135_a2 Numeric.ok_20_135_b4 Numeric.ok_20_135_b3 Numeric.ok_20_135_b2

theorem spanE20V128 : Segment data20 dataPacked20 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean20_128)
  (single mean20_129))
  (join 130 1 1
  (single mean20_130)
  (single mean20_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean20_132)
  (single mean20_133))
  (join 134 1 1
  (single mean20_134)
  (single mean20_135))))

private theorem mean20_136 : core data20 dataPacked20 136 = true :=
  numericU136 Numeric.ok_20_136_a4 Numeric.ok_20_136_a3 Numeric.ok_20_136_a2 Numeric.ok_20_136_b4 Numeric.ok_20_136_b3 Numeric.ok_20_136_b2
private theorem mean20_137 : core data20 dataPacked20 137 = true :=
  numericU137 Numeric.ok_20_137_a4 Numeric.ok_20_137_a3 Numeric.ok_20_137_a2 Numeric.ok_20_137_b4 Numeric.ok_20_137_b3 Numeric.ok_20_137_b2
private theorem mean20_138 : core data20 dataPacked20 138 = true :=
  numericU138 Numeric.ok_20_138_a4 Numeric.ok_20_138_a3 Numeric.ok_20_138_a2 Numeric.ok_20_138_b4 Numeric.ok_20_138_b3 Numeric.ok_20_138_b2
private theorem mean20_139 : core data20 dataPacked20 139 = true :=
  numericU139 Numeric.ok_20_139_a4 Numeric.ok_20_139_a3 Numeric.ok_20_139_a2 Numeric.ok_20_139_b4 Numeric.ok_20_139_b3 Numeric.ok_20_139_b2
private theorem mean20_140 : core data20 dataPacked20 140 = true :=
  numericU140 Numeric.ok_20_140_a4 Numeric.ok_20_140_a3 Numeric.ok_20_140_a2 Numeric.ok_20_140_b4 Numeric.ok_20_140_b3 Numeric.ok_20_140_b2
private theorem mean20_141 : core data20 dataPacked20 141 = true :=
  numericU141 Numeric.ok_20_141_a4 Numeric.ok_20_141_a3 Numeric.ok_20_141_a2 Numeric.ok_20_141_b4 Numeric.ok_20_141_b3 Numeric.ok_20_141_b2
private theorem mean20_142 : core data20 dataPacked20 142 = true :=
  numericU142 Numeric.ok_20_142_a4 Numeric.ok_20_142_a3 Numeric.ok_20_142_a2 Numeric.ok_20_142_b4 Numeric.ok_20_142_b3 Numeric.ok_20_142_b2
private theorem mean20_143 : core data20 dataPacked20 143 = true :=
  numericU143 Numeric.ok_20_143_a4 Numeric.ok_20_143_a3 Numeric.ok_20_143_a2 Numeric.ok_20_143_b4 Numeric.ok_20_143_b3 Numeric.ok_20_143_b2

theorem spanE20V136 : Segment data20 dataPacked20 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean20_136)
  (single mean20_137))
  (join 138 1 1
  (single mean20_138)
  (single mean20_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean20_140)
  (single mean20_141))
  (join 142 1 1
  (single mean20_142)
  (single mean20_143))))

private theorem mean20_144 : core data20 dataPacked20 144 = true :=
  numericU144 Numeric.ok_20_144_a4 Numeric.ok_20_144_a3 Numeric.ok_20_144_a2 Numeric.ok_20_144_b4 Numeric.ok_20_144_b3 Numeric.ok_20_144_b2
private theorem mean20_145 : core data20 dataPacked20 145 = true :=
  numericU145 Numeric.ok_20_145_a4 Numeric.ok_20_145_a3 Numeric.ok_20_145_a2 Numeric.ok_20_145_b4 Numeric.ok_20_145_b3 Numeric.ok_20_145_b2
private theorem mean20_146 : core data20 dataPacked20 146 = true :=
  numericU146 Numeric.ok_20_146_a4 Numeric.ok_20_146_a3 Numeric.ok_20_146_a2 Numeric.ok_20_146_b4 Numeric.ok_20_146_b3 Numeric.ok_20_146_b2
private theorem mean20_147 : core data20 dataPacked20 147 = true :=
  numericU147 Numeric.ok_20_147_a4 Numeric.ok_20_147_a3 Numeric.ok_20_147_a2 Numeric.ok_20_147_b4 Numeric.ok_20_147_b3 Numeric.ok_20_147_b2
private theorem mean20_148 : core data20 dataPacked20 148 = true :=
  numericU148 Numeric.ok_20_148_a4 Numeric.ok_20_148_a3 Numeric.ok_20_148_a2 Numeric.ok_20_148_b4 Numeric.ok_20_148_b3 Numeric.ok_20_148_b2
private theorem mean20_149 : core data20 dataPacked20 149 = true :=
  numericU149 Numeric.ok_20_149_a4 Numeric.ok_20_149_a3 Numeric.ok_20_149_a2 Numeric.ok_20_149_b4 Numeric.ok_20_149_b3 Numeric.ok_20_149_b2
private theorem mean20_150 : core data20 dataPacked20 150 = true :=
  numericU150 Numeric.ok_20_150_a4 Numeric.ok_20_150_a3 Numeric.ok_20_150_a2 Numeric.ok_20_150_b4 Numeric.ok_20_150_b3 Numeric.ok_20_150_b2
private theorem mean20_151 : core data20 dataPacked20 151 = true :=
  numericU151 Numeric.ok_20_151_a4 Numeric.ok_20_151_a3 Numeric.ok_20_151_a2 Numeric.ok_20_151_b4 Numeric.ok_20_151_b3 Numeric.ok_20_151_b2

theorem spanE20V144 : Segment data20 dataPacked20 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean20_144)
  (single mean20_145))
  (join 146 1 1
  (single mean20_146)
  (single mean20_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean20_148)
  (single mean20_149))
  (join 150 1 1
  (single mean20_150)
  (single mean20_151))))

private theorem mean20_152 : core data20 dataPacked20 152 = true :=
  numericU152 Numeric.ok_20_152_a4 Numeric.ok_20_152_a3 Numeric.ok_20_152_a2 Numeric.ok_20_152_b4 Numeric.ok_20_152_b3 Numeric.ok_20_152_b2
private theorem mean20_153 : core data20 dataPacked20 153 = true :=
  numericU153 Numeric.ok_20_153_a4 Numeric.ok_20_153_a3 Numeric.ok_20_153_a2 Numeric.ok_20_153_b4 Numeric.ok_20_153_b3 Numeric.ok_20_153_b2
private theorem mean20_154 : core data20 dataPacked20 154 = true :=
  numericU154 Numeric.ok_20_154_a4 Numeric.ok_20_154_a3 Numeric.ok_20_154_a2 Numeric.ok_20_154_b4 Numeric.ok_20_154_b3 Numeric.ok_20_154_b2
private theorem mean20_155 : core data20 dataPacked20 155 = true :=
  numericU155 Numeric.ok_20_155_a4 Numeric.ok_20_155_a3 Numeric.ok_20_155_a2 Numeric.ok_20_155_b4 Numeric.ok_20_155_b3 Numeric.ok_20_155_b2
private theorem mean20_156 : core data20 dataPacked20 156 = true :=
  numericU156 Numeric.ok_20_156_a4 Numeric.ok_20_156_a3 Numeric.ok_20_156_a2 Numeric.ok_20_156_b4 Numeric.ok_20_156_b3 Numeric.ok_20_156_b2
private theorem mean20_157 : core data20 dataPacked20 157 = true :=
  numericU157 Numeric.ok_20_157_a4 Numeric.ok_20_157_a3 Numeric.ok_20_157_a2 Numeric.ok_20_157_b4 Numeric.ok_20_157_b3 Numeric.ok_20_157_b2
private theorem mean20_158 : core data20 dataPacked20 158 = true :=
  numericU158 Numeric.ok_20_158_a4 Numeric.ok_20_158_a3 Numeric.ok_20_158_a2 Numeric.ok_20_158_b4 Numeric.ok_20_158_b3 Numeric.ok_20_158_b2
private theorem mean20_159 : core data20 dataPacked20 159 = true :=
  numericU159 Numeric.ok_20_159_a4 Numeric.ok_20_159_a3 Numeric.ok_20_159_a2 Numeric.ok_20_159_b4 Numeric.ok_20_159_b3 Numeric.ok_20_159_b2

theorem spanE20V152 : Segment data20 dataPacked20 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean20_152)
  (single mean20_153))
  (join 154 1 1
  (single mean20_154)
  (single mean20_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean20_156)
  (single mean20_157))
  (join 158 1 1
  (single mean20_158)
  (single mean20_159))))

private theorem mean20_160 : core data20 dataPacked20 160 = true :=
  numericU160 Numeric.ok_20_160_a4 Numeric.ok_20_160_a3 Numeric.ok_20_160_a2 Numeric.ok_20_160_b4 Numeric.ok_20_160_b3 Numeric.ok_20_160_b2
private theorem mean20_161 : core data20 dataPacked20 161 = true :=
  numericU161 Numeric.ok_20_161_a4 Numeric.ok_20_161_a3 Numeric.ok_20_161_a2 Numeric.ok_20_161_b4 Numeric.ok_20_161_b3 Numeric.ok_20_161_b2
private theorem mean20_162 : core data20 dataPacked20 162 = true :=
  numericU162 Numeric.ok_20_162_a4 Numeric.ok_20_162_a3 Numeric.ok_20_162_a2 Numeric.ok_20_162_b4 Numeric.ok_20_162_b3 Numeric.ok_20_162_b2
private theorem mean20_163 : core data20 dataPacked20 163 = true :=
  numericU163 Numeric.ok_20_163_a4 Numeric.ok_20_163_a3 Numeric.ok_20_163_a2 Numeric.ok_20_163_b4 Numeric.ok_20_163_b3 Numeric.ok_20_163_b2
private theorem mean20_164 : core data20 dataPacked20 164 = true :=
  numericU164 Numeric.ok_20_164_a4 Numeric.ok_20_164_a3 Numeric.ok_20_164_a2 Numeric.ok_20_164_b4 Numeric.ok_20_164_b3 Numeric.ok_20_164_b2
private theorem mean20_165 : core data20 dataPacked20 165 = true :=
  numericU165 Numeric.ok_20_165_a4 Numeric.ok_20_165_a3 Numeric.ok_20_165_a2 Numeric.ok_20_165_b4 Numeric.ok_20_165_b3 Numeric.ok_20_165_b2
private theorem mean20_166 : core data20 dataPacked20 166 = true :=
  numericU166 Numeric.ok_20_166_a4 Numeric.ok_20_166_a3 Numeric.ok_20_166_a2 Numeric.ok_20_166_b4 Numeric.ok_20_166_b3 Numeric.ok_20_166_b2
private theorem mean20_167 : core data20 dataPacked20 167 = true :=
  numericU167 Numeric.ok_20_167_a4 Numeric.ok_20_167_a3 Numeric.ok_20_167_a2 Numeric.ok_20_167_b4 Numeric.ok_20_167_b3 Numeric.ok_20_167_b2

theorem spanE20V160 : Segment data20 dataPacked20 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean20_160)
  (single mean20_161))
  (join 162 1 1
  (single mean20_162)
  (single mean20_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean20_164)
  (single mean20_165))
  (join 166 1 1
  (single mean20_166)
  (single mean20_167))))

private theorem mean20_168 : core data20 dataPacked20 168 = true :=
  numericU168 Numeric.ok_20_168_a4 Numeric.ok_20_168_a3 Numeric.ok_20_168_a2 Numeric.ok_20_168_b4 Numeric.ok_20_168_b3 Numeric.ok_20_168_b2
private theorem mean20_169 : core data20 dataPacked20 169 = true :=
  numericU169 Numeric.ok_20_169_a4 Numeric.ok_20_169_a3 Numeric.ok_20_169_a2 Numeric.ok_20_169_b4 Numeric.ok_20_169_b3 Numeric.ok_20_169_b2
private theorem mean20_170 : core data20 dataPacked20 170 = true :=
  numericU170 Numeric.ok_20_170_a4 Numeric.ok_20_170_a3 Numeric.ok_20_170_a2 Numeric.ok_20_170_b4 Numeric.ok_20_170_b3 Numeric.ok_20_170_b2
private theorem mean20_171 : core data20 dataPacked20 171 = true :=
  numericU171 Numeric.ok_20_171_a4 Numeric.ok_20_171_a3 Numeric.ok_20_171_a2 Numeric.ok_20_171_b4 Numeric.ok_20_171_b3 Numeric.ok_20_171_b2
private theorem mean20_172 : core data20 dataPacked20 172 = true :=
  numericU172 Numeric.ok_20_172_a4 Numeric.ok_20_172_a3 Numeric.ok_20_172_a2 Numeric.ok_20_172_b4 Numeric.ok_20_172_b3 Numeric.ok_20_172_b2
private theorem mean20_173 : core data20 dataPacked20 173 = true :=
  numericU173 Numeric.ok_20_173_a4 Numeric.ok_20_173_a3 Numeric.ok_20_173_a2 Numeric.ok_20_173_b4 Numeric.ok_20_173_b3 Numeric.ok_20_173_b2
private theorem mean20_174 : core data20 dataPacked20 174 = true :=
  numericU174 Numeric.ok_20_174_a4 Numeric.ok_20_174_a3 Numeric.ok_20_174_a2 Numeric.ok_20_174_b4 Numeric.ok_20_174_b3 Numeric.ok_20_174_b2
private theorem mean20_175 : core data20 dataPacked20 175 = true :=
  numericU175 Numeric.ok_20_175_a4 Numeric.ok_20_175_a3 Numeric.ok_20_175_a2 Numeric.ok_20_175_b4 Numeric.ok_20_175_b3 Numeric.ok_20_175_b2

theorem spanE20V168 : Segment data20 dataPacked20 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean20_168)
  (single mean20_169))
  (join 170 1 1
  (single mean20_170)
  (single mean20_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean20_172)
  (single mean20_173))
  (join 174 1 1
  (single mean20_174)
  (single mean20_175))))

private theorem mean20_176 : core data20 dataPacked20 176 = true :=
  numericU176 Numeric.ok_20_176_a4 Numeric.ok_20_176_a3 Numeric.ok_20_176_a2 Numeric.ok_20_176_b4 Numeric.ok_20_176_b3 Numeric.ok_20_176_b2
private theorem mean20_177 : core data20 dataPacked20 177 = true :=
  numericU177 Numeric.ok_20_177_a4 Numeric.ok_20_177_a3 Numeric.ok_20_177_a2 Numeric.ok_20_177_b4 Numeric.ok_20_177_b3 Numeric.ok_20_177_b2
private theorem mean20_178 : core data20 dataPacked20 178 = true :=
  numericU178 Numeric.ok_20_178_a4 Numeric.ok_20_178_a3 Numeric.ok_20_178_a2 Numeric.ok_20_178_b4 Numeric.ok_20_178_b3 Numeric.ok_20_178_b2
private theorem mean20_179 : core data20 dataPacked20 179 = true :=
  numericU179 Numeric.ok_20_179_a4 Numeric.ok_20_179_a3 Numeric.ok_20_179_a2 Numeric.ok_20_179_b4 Numeric.ok_20_179_b3 Numeric.ok_20_179_b2
private theorem mean20_180 : core data20 dataPacked20 180 = true :=
  numericU180 Numeric.ok_20_180_a4 Numeric.ok_20_180_a3 Numeric.ok_20_180_a2 Numeric.ok_20_180_b4 Numeric.ok_20_180_b3 Numeric.ok_20_180_b2
private theorem mean20_181 : core data20 dataPacked20 181 = true :=
  numericU181 Numeric.ok_20_181_a4 Numeric.ok_20_181_a3 Numeric.ok_20_181_a2 Numeric.ok_20_181_b4 Numeric.ok_20_181_b3 Numeric.ok_20_181_b2
private theorem mean20_182 : core data20 dataPacked20 182 = true :=
  numericU182 Numeric.ok_20_182_a4 Numeric.ok_20_182_a3 Numeric.ok_20_182_a2 Numeric.ok_20_182_b4 Numeric.ok_20_182_b3 Numeric.ok_20_182_b2
private theorem mean20_183 : core data20 dataPacked20 183 = true :=
  numericU183 Numeric.ok_20_183_a4 Numeric.ok_20_183_a3 Numeric.ok_20_183_a2 Numeric.ok_20_183_b4 Numeric.ok_20_183_b3 Numeric.ok_20_183_b2

theorem spanE20V176 : Segment data20 dataPacked20 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean20_176)
  (single mean20_177))
  (join 178 1 1
  (single mean20_178)
  (single mean20_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean20_180)
  (single mean20_181))
  (join 182 1 1
  (single mean20_182)
  (single mean20_183))))

private theorem mean20_184 : core data20 dataPacked20 184 = true :=
  numericU184 Numeric.ok_20_184_a4 Numeric.ok_20_184_a3 Numeric.ok_20_184_a2 Numeric.ok_20_184_b4 Numeric.ok_20_184_b3 Numeric.ok_20_184_b2
private theorem mean20_185 : core data20 dataPacked20 185 = true :=
  numericU185 Numeric.ok_20_185_a4 Numeric.ok_20_185_a3 Numeric.ok_20_185_a2 Numeric.ok_20_185_b4 Numeric.ok_20_185_b3 Numeric.ok_20_185_b2
private theorem mean20_186 : core data20 dataPacked20 186 = true :=
  numericU186 Numeric.ok_20_186_a4 Numeric.ok_20_186_a3 Numeric.ok_20_186_a2 Numeric.ok_20_186_b4 Numeric.ok_20_186_b3 Numeric.ok_20_186_b2
private theorem mean20_187 : core data20 dataPacked20 187 = true :=
  numericU187 Numeric.ok_20_187_a4 Numeric.ok_20_187_a3 Numeric.ok_20_187_a2 Numeric.ok_20_187_b4 Numeric.ok_20_187_b3 Numeric.ok_20_187_b2
private theorem mean20_188 : core data20 dataPacked20 188 = true :=
  numericU188 Numeric.ok_20_188_a4 Numeric.ok_20_188_a3 Numeric.ok_20_188_a2 Numeric.ok_20_188_b4 Numeric.ok_20_188_b3 Numeric.ok_20_188_b2
private theorem mean20_189 : core data20 dataPacked20 189 = true :=
  numericU189 Numeric.ok_20_189_a4 Numeric.ok_20_189_a3 Numeric.ok_20_189_a2 Numeric.ok_20_189_b4 Numeric.ok_20_189_b3 Numeric.ok_20_189_b2
private theorem mean20_190 : core data20 dataPacked20 190 = true :=
  numericU190 Numeric.ok_20_190_a4 Numeric.ok_20_190_a3 Numeric.ok_20_190_a2 Numeric.ok_20_190_b4 Numeric.ok_20_190_b3 Numeric.ok_20_190_b2
private theorem mean20_191 : core data20 dataPacked20 191 = true :=
  numericU191 Numeric.ok_20_191_a4 Numeric.ok_20_191_a3 Numeric.ok_20_191_a2 Numeric.ok_20_191_b4 Numeric.ok_20_191_b3 Numeric.ok_20_191_b2

theorem spanE20V184 : Segment data20 dataPacked20 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean20_184)
  (single mean20_185))
  (join 186 1 1
  (single mean20_186)
  (single mean20_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean20_188)
  (single mean20_189))
  (join 190 1 1
  (single mean20_190)
  (single mean20_191))))

private theorem mean20_192 : core data20 dataPacked20 192 = true :=
  numericU192 Numeric.ok_20_192_a4 Numeric.ok_20_192_a3 Numeric.ok_20_192_a2 Numeric.ok_20_192_b4 Numeric.ok_20_192_b3 Numeric.ok_20_192_b2
private theorem mean20_193 : core data20 dataPacked20 193 = true :=
  numericU193 Numeric.ok_20_193_a4 Numeric.ok_20_193_a3 Numeric.ok_20_193_a2 Numeric.ok_20_193_b4 Numeric.ok_20_193_b3 Numeric.ok_20_193_b2
private theorem mean20_194 : core data20 dataPacked20 194 = true :=
  numericU194 Numeric.ok_20_194_a4 Numeric.ok_20_194_a3 Numeric.ok_20_194_a2 Numeric.ok_20_194_b4 Numeric.ok_20_194_b3 Numeric.ok_20_194_b2
private theorem mean20_195 : core data20 dataPacked20 195 = true :=
  numericU195 Numeric.ok_20_195_a4 Numeric.ok_20_195_a3 Numeric.ok_20_195_a2 Numeric.ok_20_195_b4 Numeric.ok_20_195_b3 Numeric.ok_20_195_b2
private theorem mean20_196 : core data20 dataPacked20 196 = true :=
  numericU196 Numeric.ok_20_196_a4 Numeric.ok_20_196_a3 Numeric.ok_20_196_a2 Numeric.ok_20_196_b4 Numeric.ok_20_196_b3 Numeric.ok_20_196_b2
private theorem mean20_197 : core data20 dataPacked20 197 = true :=
  numericU197 Numeric.ok_20_197_a4 Numeric.ok_20_197_a3 Numeric.ok_20_197_a2 Numeric.ok_20_197_b4 Numeric.ok_20_197_b3 Numeric.ok_20_197_b2
private theorem mean20_198 : core data20 dataPacked20 198 = true :=
  numericU198 Numeric.ok_20_198_a4 Numeric.ok_20_198_a3 Numeric.ok_20_198_a2 Numeric.ok_20_198_b4 Numeric.ok_20_198_b3 Numeric.ok_20_198_b2
private theorem mean20_199 : core data20 dataPacked20 199 = true :=
  numericU199 Numeric.ok_20_199_a4 Numeric.ok_20_199_a3 Numeric.ok_20_199_a2 Numeric.ok_20_199_b4 Numeric.ok_20_199_b3 Numeric.ok_20_199_b2

theorem spanE20V192 : Segment data20 dataPacked20 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean20_192)
  (single mean20_193))
  (join 194 1 1
  (single mean20_194)
  (single mean20_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean20_196)
  (single mean20_197))
  (join 198 1 1
  (single mean20_198)
  (single mean20_199))))

private theorem mean20_200 : core data20 dataPacked20 200 = true :=
  numericU200 Numeric.ok_20_200_a4 Numeric.ok_20_200_a3 Numeric.ok_20_200_b4 Numeric.ok_20_200_b3
private theorem mean20_201 : core data20 dataPacked20 201 = true :=
  numericU201 Numeric.ok_20_201_a4 Numeric.ok_20_201_a3 Numeric.ok_20_201_b4 Numeric.ok_20_201_b3
private theorem mean20_202 : core data20 dataPacked20 202 = true :=
  numericU202 Numeric.ok_20_202_a4 Numeric.ok_20_202_a3 Numeric.ok_20_202_b4 Numeric.ok_20_202_b3
private theorem mean20_203 : core data20 dataPacked20 203 = true :=
  numericU203 Numeric.ok_20_203_a4 Numeric.ok_20_203_a3 Numeric.ok_20_203_b4 Numeric.ok_20_203_b3
private theorem mean20_204 : core data20 dataPacked20 204 = true :=
  numericU204 Numeric.ok_20_204_a4 Numeric.ok_20_204_a3 Numeric.ok_20_204_b4 Numeric.ok_20_204_b3
private theorem mean20_205 : core data20 dataPacked20 205 = true :=
  numericU205 Numeric.ok_20_205_a4 Numeric.ok_20_205_a3 Numeric.ok_20_205_b4 Numeric.ok_20_205_b3
private theorem mean20_206 : core data20 dataPacked20 206 = true :=
  numericU206 Numeric.ok_20_206_a4 Numeric.ok_20_206_a3 Numeric.ok_20_206_b4 Numeric.ok_20_206_b3
private theorem mean20_207 : core data20 dataPacked20 207 = true :=
  numericU207 Numeric.ok_20_207_a4 Numeric.ok_20_207_a3 Numeric.ok_20_207_b4 Numeric.ok_20_207_b3

theorem spanE20V200 : Segment data20 dataPacked20 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean20_200)
  (single mean20_201))
  (join 202 1 1
  (single mean20_202)
  (single mean20_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean20_204)
  (single mean20_205))
  (join 206 1 1
  (single mean20_206)
  (single mean20_207))))

private theorem mean20_208 : core data20 dataPacked20 208 = true :=
  numericU208 Numeric.ok_20_208_a4 Numeric.ok_20_208_a3 Numeric.ok_20_208_b4 Numeric.ok_20_208_b3
private theorem mean20_209 : core data20 dataPacked20 209 = true :=
  numericU209 Numeric.ok_20_209_a4 Numeric.ok_20_209_a3 Numeric.ok_20_209_b4 Numeric.ok_20_209_b3
private theorem mean20_210 : core data20 dataPacked20 210 = true :=
  numericU210 Numeric.ok_20_210_a4 Numeric.ok_20_210_a3 Numeric.ok_20_210_b4 Numeric.ok_20_210_b3
private theorem mean20_211 : core data20 dataPacked20 211 = true :=
  numericU211 Numeric.ok_20_211_a4 Numeric.ok_20_211_a3 Numeric.ok_20_211_b4 Numeric.ok_20_211_b3
private theorem mean20_212 : core data20 dataPacked20 212 = true :=
  numericU212 Numeric.ok_20_212_a4 Numeric.ok_20_212_a3 Numeric.ok_20_212_b4 Numeric.ok_20_212_b3
private theorem mean20_213 : core data20 dataPacked20 213 = true :=
  numericU213 Numeric.ok_20_213_a4 Numeric.ok_20_213_a3 Numeric.ok_20_213_b4 Numeric.ok_20_213_b3
private theorem mean20_214 : core data20 dataPacked20 214 = true :=
  numericU214 Numeric.ok_20_214_a4 Numeric.ok_20_214_a3 Numeric.ok_20_214_b4 Numeric.ok_20_214_b3
private theorem mean20_215 : core data20 dataPacked20 215 = true :=
  numericU215 Numeric.ok_20_215_a4 Numeric.ok_20_215_a3 Numeric.ok_20_215_b4 Numeric.ok_20_215_b3

theorem spanE20V208 : Segment data20 dataPacked20 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean20_208)
  (single mean20_209))
  (join 210 1 1
  (single mean20_210)
  (single mean20_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean20_212)
  (single mean20_213))
  (join 214 1 1
  (single mean20_214)
  (single mean20_215))))

private theorem mean20_216 : core data20 dataPacked20 216 = true :=
  numericU216 Numeric.ok_20_216_a4 Numeric.ok_20_216_a3 Numeric.ok_20_216_b4 Numeric.ok_20_216_b3
private theorem mean20_217 : core data20 dataPacked20 217 = true :=
  numericU217 Numeric.ok_20_217_a4 Numeric.ok_20_217_a3 Numeric.ok_20_217_b4 Numeric.ok_20_217_b3
private theorem mean20_218 : core data20 dataPacked20 218 = true :=
  numericU218 Numeric.ok_20_218_a4 Numeric.ok_20_218_a3 Numeric.ok_20_218_b4 Numeric.ok_20_218_b3
private theorem mean20_219 : core data20 dataPacked20 219 = true :=
  numericU219 Numeric.ok_20_219_a4 Numeric.ok_20_219_a3 Numeric.ok_20_219_b4 Numeric.ok_20_219_b3
private theorem mean20_220 : core data20 dataPacked20 220 = true :=
  numericU220 Numeric.ok_20_220_a4 Numeric.ok_20_220_a3 Numeric.ok_20_220_b4 Numeric.ok_20_220_b3
private theorem mean20_221 : core data20 dataPacked20 221 = true :=
  numericU221 Numeric.ok_20_221_a4 Numeric.ok_20_221_a3 Numeric.ok_20_221_b4 Numeric.ok_20_221_b3
private theorem mean20_222 : core data20 dataPacked20 222 = true :=
  numericU222 Numeric.ok_20_222_a4 Numeric.ok_20_222_a3 Numeric.ok_20_222_b4 Numeric.ok_20_222_b3
private theorem mean20_223 : core data20 dataPacked20 223 = true :=
  numericU223 Numeric.ok_20_223_a4 Numeric.ok_20_223_a3 Numeric.ok_20_223_b4 Numeric.ok_20_223_b3

theorem spanE20V216 : Segment data20 dataPacked20 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean20_216)
  (single mean20_217))
  (join 218 1 1
  (single mean20_218)
  (single mean20_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean20_220)
  (single mean20_221))
  (join 222 1 1
  (single mean20_222)
  (single mean20_223))))

private theorem mean20_224 : core data20 dataPacked20 224 = true :=
  numericU224 Numeric.ok_20_224_a4 Numeric.ok_20_224_a3 Numeric.ok_20_224_b4 Numeric.ok_20_224_b3
private theorem mean20_225 : core data20 dataPacked20 225 = true :=
  numericU225 Numeric.ok_20_225_a4 Numeric.ok_20_225_a3 Numeric.ok_20_225_b4 Numeric.ok_20_225_b3
private theorem mean20_226 : core data20 dataPacked20 226 = true :=
  numericU226 Numeric.ok_20_226_a4 Numeric.ok_20_226_a3 Numeric.ok_20_226_b4 Numeric.ok_20_226_b3
private theorem mean20_227 : core data20 dataPacked20 227 = true :=
  numericU227 Numeric.ok_20_227_a4 Numeric.ok_20_227_a3 Numeric.ok_20_227_b4 Numeric.ok_20_227_b3
private theorem mean20_228 : core data20 dataPacked20 228 = true :=
  numericU228 Numeric.ok_20_228_a4 Numeric.ok_20_228_a3 Numeric.ok_20_228_b4 Numeric.ok_20_228_b3
private theorem mean20_229 : core data20 dataPacked20 229 = true :=
  numericU229 Numeric.ok_20_229_a4 Numeric.ok_20_229_a3 Numeric.ok_20_229_b4 Numeric.ok_20_229_b3
private theorem mean20_230 : core data20 dataPacked20 230 = true :=
  numericU230 Numeric.ok_20_230_a4 Numeric.ok_20_230_a3 Numeric.ok_20_230_b4 Numeric.ok_20_230_b3
private theorem mean20_231 : core data20 dataPacked20 231 = true :=
  numericU231 Numeric.ok_20_231_a4 Numeric.ok_20_231_a3 Numeric.ok_20_231_b4 Numeric.ok_20_231_b3

theorem spanE20V224 : Segment data20 dataPacked20 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean20_224)
  (single mean20_225))
  (join 226 1 1
  (single mean20_226)
  (single mean20_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean20_228)
  (single mean20_229))
  (join 230 1 1
  (single mean20_230)
  (single mean20_231))))

private theorem mean20_232 : core data20 dataPacked20 232 = true :=
  numericU232 Numeric.ok_20_232_a4 Numeric.ok_20_232_a3 Numeric.ok_20_232_b4 Numeric.ok_20_232_b3
private theorem mean20_233 : core data20 dataPacked20 233 = true :=
  numericU233 Numeric.ok_20_233_a4 Numeric.ok_20_233_a3 Numeric.ok_20_233_b4 Numeric.ok_20_233_b3
private theorem mean20_234 : core data20 dataPacked20 234 = true :=
  numericU234 Numeric.ok_20_234_a4 Numeric.ok_20_234_a3 Numeric.ok_20_234_b4 Numeric.ok_20_234_b3
private theorem mean20_235 : core data20 dataPacked20 235 = true :=
  numericU235 Numeric.ok_20_235_a4 Numeric.ok_20_235_a3 Numeric.ok_20_235_b4 Numeric.ok_20_235_b3
private theorem mean20_236 : core data20 dataPacked20 236 = true :=
  numericU236 Numeric.ok_20_236_a4 Numeric.ok_20_236_a3 Numeric.ok_20_236_b4 Numeric.ok_20_236_b3
private theorem mean20_237 : core data20 dataPacked20 237 = true :=
  numericU237 Numeric.ok_20_237_a4 Numeric.ok_20_237_a3 Numeric.ok_20_237_b4 Numeric.ok_20_237_b3
private theorem mean20_238 : core data20 dataPacked20 238 = true :=
  numericU238 Numeric.ok_20_238_a4 Numeric.ok_20_238_a3 Numeric.ok_20_238_b4 Numeric.ok_20_238_b3
private theorem mean20_239 : core data20 dataPacked20 239 = true :=
  numericU239 Numeric.ok_20_239_a4 Numeric.ok_20_239_a3 Numeric.ok_20_239_b4 Numeric.ok_20_239_b3

theorem spanE20V232 : Segment data20 dataPacked20 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean20_232)
  (single mean20_233))
  (join 234 1 1
  (single mean20_234)
  (single mean20_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean20_236)
  (single mean20_237))
  (join 238 1 1
  (single mean20_238)
  (single mean20_239))))

private theorem mean20_240 : core data20 dataPacked20 240 = true :=
  numericU240 Numeric.ok_20_240_a4 Numeric.ok_20_240_a3 Numeric.ok_20_240_b4 Numeric.ok_20_240_b3
private theorem mean20_241 : core data20 dataPacked20 241 = true :=
  numericU241 Numeric.ok_20_241_a4 Numeric.ok_20_241_a3 Numeric.ok_20_241_b4 Numeric.ok_20_241_b3
private theorem mean20_242 : core data20 dataPacked20 242 = true :=
  numericU242 Numeric.ok_20_242_a4 Numeric.ok_20_242_a3 Numeric.ok_20_242_b4 Numeric.ok_20_242_b3
private theorem mean20_243 : core data20 dataPacked20 243 = true :=
  numericU243 Numeric.ok_20_243_a4 Numeric.ok_20_243_a3 Numeric.ok_20_243_b4 Numeric.ok_20_243_b3
private theorem mean20_244 : core data20 dataPacked20 244 = true :=
  numericU244 Numeric.ok_20_244_a4 Numeric.ok_20_244_a3 Numeric.ok_20_244_b4 Numeric.ok_20_244_b3
private theorem mean20_245 : core data20 dataPacked20 245 = true :=
  numericU245 Numeric.ok_20_245_a4 Numeric.ok_20_245_a3 Numeric.ok_20_245_b4 Numeric.ok_20_245_b3
private theorem mean20_246 : core data20 dataPacked20 246 = true :=
  numericU246 Numeric.ok_20_246_a4 Numeric.ok_20_246_a3 Numeric.ok_20_246_b4 Numeric.ok_20_246_b3
private theorem mean20_247 : core data20 dataPacked20 247 = true :=
  numericU247 Numeric.ok_20_247_a4 Numeric.ok_20_247_a3 Numeric.ok_20_247_b4 Numeric.ok_20_247_b3

theorem spanE20V240 : Segment data20 dataPacked20 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean20_240)
  (single mean20_241))
  (join 242 1 1
  (single mean20_242)
  (single mean20_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean20_244)
  (single mean20_245))
  (join 246 1 1
  (single mean20_246)
  (single mean20_247))))


end Reservations.Exterior.CertKernel.Ultra
