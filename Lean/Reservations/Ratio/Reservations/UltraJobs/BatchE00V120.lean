import Reservations.UltraData00
import Reservations.TestU080
import Reservations.TestU160
import Reservations.Numeric.E00V120
import Reservations.Numeric.E00V128
import Reservations.Numeric.E00V136
import Reservations.Numeric.E00V144
import Reservations.Numeric.E00V152
import Reservations.Numeric.E00V160
import Reservations.Numeric.E00V168
import Reservations.Numeric.E00V176
import Reservations.Numeric.E00V184
import Reservations.Numeric.E00V192
import Reservations.Numeric.E00V200
import Reservations.Numeric.E00V208
import Reservations.Numeric.E00V216
import Reservations.Numeric.E00V224
import Reservations.Numeric.E00V232

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean00_120 : core data00 dataPacked00 120 = true :=
  numericU120 Numeric.ok_00_120_a4 Numeric.ok_00_120_a3 Numeric.ok_00_120_a2 Numeric.ok_00_120_b4 Numeric.ok_00_120_b3 Numeric.ok_00_120_b2
private theorem mean00_121 : core data00 dataPacked00 121 = true :=
  numericU121 Numeric.ok_00_121_a4 Numeric.ok_00_121_a3 Numeric.ok_00_121_a2 Numeric.ok_00_121_b4 Numeric.ok_00_121_b3 Numeric.ok_00_121_b2
private theorem mean00_122 : core data00 dataPacked00 122 = true :=
  numericU122 Numeric.ok_00_122_a4 Numeric.ok_00_122_a3 Numeric.ok_00_122_a2 Numeric.ok_00_122_b4 Numeric.ok_00_122_b3 Numeric.ok_00_122_b2
private theorem mean00_123 : core data00 dataPacked00 123 = true :=
  numericU123 Numeric.ok_00_123_a4 Numeric.ok_00_123_a3 Numeric.ok_00_123_a2 Numeric.ok_00_123_b4 Numeric.ok_00_123_b3 Numeric.ok_00_123_b2
private theorem mean00_124 : core data00 dataPacked00 124 = true :=
  numericU124 Numeric.ok_00_124_a4 Numeric.ok_00_124_a3 Numeric.ok_00_124_a2 Numeric.ok_00_124_b4 Numeric.ok_00_124_b3 Numeric.ok_00_124_b2
private theorem mean00_125 : core data00 dataPacked00 125 = true :=
  numericU125 Numeric.ok_00_125_a4 Numeric.ok_00_125_a3 Numeric.ok_00_125_a2 Numeric.ok_00_125_b4 Numeric.ok_00_125_b3 Numeric.ok_00_125_b2
private theorem mean00_126 : core data00 dataPacked00 126 = true :=
  numericU126 Numeric.ok_00_126_a4 Numeric.ok_00_126_a3 Numeric.ok_00_126_a2 Numeric.ok_00_126_b4 Numeric.ok_00_126_b3 Numeric.ok_00_126_b2
private theorem mean00_127 : core data00 dataPacked00 127 = true :=
  numericU127 Numeric.ok_00_127_a4 Numeric.ok_00_127_a3 Numeric.ok_00_127_a2 Numeric.ok_00_127_b4 Numeric.ok_00_127_b3 Numeric.ok_00_127_b2

theorem spanE00V120 : Segment data00 dataPacked00 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean00_120)
  (single mean00_121))
  (join 122 1 1
  (single mean00_122)
  (single mean00_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean00_124)
  (single mean00_125))
  (join 126 1 1
  (single mean00_126)
  (single mean00_127))))

private theorem mean00_128 : core data00 dataPacked00 128 = true :=
  numericU128 Numeric.ok_00_128_a4 Numeric.ok_00_128_a3 Numeric.ok_00_128_a2 Numeric.ok_00_128_b4 Numeric.ok_00_128_b3 Numeric.ok_00_128_b2
private theorem mean00_129 : core data00 dataPacked00 129 = true :=
  numericU129 Numeric.ok_00_129_a4 Numeric.ok_00_129_a3 Numeric.ok_00_129_a2 Numeric.ok_00_129_b4 Numeric.ok_00_129_b3 Numeric.ok_00_129_b2
private theorem mean00_130 : core data00 dataPacked00 130 = true :=
  numericU130 Numeric.ok_00_130_a4 Numeric.ok_00_130_a3 Numeric.ok_00_130_a2 Numeric.ok_00_130_b4 Numeric.ok_00_130_b3 Numeric.ok_00_130_b2
private theorem mean00_131 : core data00 dataPacked00 131 = true :=
  numericU131 Numeric.ok_00_131_a4 Numeric.ok_00_131_a3 Numeric.ok_00_131_a2 Numeric.ok_00_131_b4 Numeric.ok_00_131_b3 Numeric.ok_00_131_b2
private theorem mean00_132 : core data00 dataPacked00 132 = true :=
  numericU132 Numeric.ok_00_132_a4 Numeric.ok_00_132_a3 Numeric.ok_00_132_a2 Numeric.ok_00_132_b4 Numeric.ok_00_132_b3 Numeric.ok_00_132_b2
private theorem mean00_133 : core data00 dataPacked00 133 = true :=
  numericU133 Numeric.ok_00_133_a4 Numeric.ok_00_133_a3 Numeric.ok_00_133_a2 Numeric.ok_00_133_b4 Numeric.ok_00_133_b3 Numeric.ok_00_133_b2
private theorem mean00_134 : core data00 dataPacked00 134 = true :=
  numericU134 Numeric.ok_00_134_a4 Numeric.ok_00_134_a3 Numeric.ok_00_134_a2 Numeric.ok_00_134_b4 Numeric.ok_00_134_b3 Numeric.ok_00_134_b2
private theorem mean00_135 : core data00 dataPacked00 135 = true :=
  numericU135 Numeric.ok_00_135_a4 Numeric.ok_00_135_a3 Numeric.ok_00_135_a2 Numeric.ok_00_135_b4 Numeric.ok_00_135_b3 Numeric.ok_00_135_b2

theorem spanE00V128 : Segment data00 dataPacked00 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean00_128)
  (single mean00_129))
  (join 130 1 1
  (single mean00_130)
  (single mean00_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean00_132)
  (single mean00_133))
  (join 134 1 1
  (single mean00_134)
  (single mean00_135))))

private theorem mean00_136 : core data00 dataPacked00 136 = true :=
  numericU136 Numeric.ok_00_136_a4 Numeric.ok_00_136_a3 Numeric.ok_00_136_a2 Numeric.ok_00_136_b4 Numeric.ok_00_136_b3 Numeric.ok_00_136_b2
private theorem mean00_137 : core data00 dataPacked00 137 = true :=
  numericU137 Numeric.ok_00_137_a4 Numeric.ok_00_137_a3 Numeric.ok_00_137_a2 Numeric.ok_00_137_b4 Numeric.ok_00_137_b3 Numeric.ok_00_137_b2
private theorem mean00_138 : core data00 dataPacked00 138 = true :=
  numericU138 Numeric.ok_00_138_a4 Numeric.ok_00_138_a3 Numeric.ok_00_138_a2 Numeric.ok_00_138_b4 Numeric.ok_00_138_b3 Numeric.ok_00_138_b2
private theorem mean00_139 : core data00 dataPacked00 139 = true :=
  numericU139 Numeric.ok_00_139_a4 Numeric.ok_00_139_a3 Numeric.ok_00_139_a2 Numeric.ok_00_139_b4 Numeric.ok_00_139_b3 Numeric.ok_00_139_b2
private theorem mean00_140 : core data00 dataPacked00 140 = true :=
  numericU140 Numeric.ok_00_140_a4 Numeric.ok_00_140_a3 Numeric.ok_00_140_a2 Numeric.ok_00_140_b4 Numeric.ok_00_140_b3 Numeric.ok_00_140_b2
private theorem mean00_141 : core data00 dataPacked00 141 = true :=
  numericU141 Numeric.ok_00_141_a4 Numeric.ok_00_141_a3 Numeric.ok_00_141_a2 Numeric.ok_00_141_b4 Numeric.ok_00_141_b3 Numeric.ok_00_141_b2
private theorem mean00_142 : core data00 dataPacked00 142 = true :=
  numericU142 Numeric.ok_00_142_a4 Numeric.ok_00_142_a3 Numeric.ok_00_142_a2 Numeric.ok_00_142_b4 Numeric.ok_00_142_b3 Numeric.ok_00_142_b2
private theorem mean00_143 : core data00 dataPacked00 143 = true :=
  numericU143 Numeric.ok_00_143_a4 Numeric.ok_00_143_a3 Numeric.ok_00_143_a2 Numeric.ok_00_143_b4 Numeric.ok_00_143_b3 Numeric.ok_00_143_b2

theorem spanE00V136 : Segment data00 dataPacked00 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean00_136)
  (single mean00_137))
  (join 138 1 1
  (single mean00_138)
  (single mean00_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean00_140)
  (single mean00_141))
  (join 142 1 1
  (single mean00_142)
  (single mean00_143))))

private theorem mean00_144 : core data00 dataPacked00 144 = true :=
  numericU144 Numeric.ok_00_144_a4 Numeric.ok_00_144_a3 Numeric.ok_00_144_a2 Numeric.ok_00_144_b4 Numeric.ok_00_144_b3 Numeric.ok_00_144_b2
private theorem mean00_145 : core data00 dataPacked00 145 = true :=
  numericU145 Numeric.ok_00_145_a4 Numeric.ok_00_145_a3 Numeric.ok_00_145_a2 Numeric.ok_00_145_b4 Numeric.ok_00_145_b3 Numeric.ok_00_145_b2
private theorem mean00_146 : core data00 dataPacked00 146 = true :=
  numericU146 Numeric.ok_00_146_a4 Numeric.ok_00_146_a3 Numeric.ok_00_146_a2 Numeric.ok_00_146_b4 Numeric.ok_00_146_b3 Numeric.ok_00_146_b2
private theorem mean00_147 : core data00 dataPacked00 147 = true :=
  numericU147 Numeric.ok_00_147_a4 Numeric.ok_00_147_a3 Numeric.ok_00_147_a2 Numeric.ok_00_147_b4 Numeric.ok_00_147_b3 Numeric.ok_00_147_b2
private theorem mean00_148 : core data00 dataPacked00 148 = true :=
  numericU148 Numeric.ok_00_148_a4 Numeric.ok_00_148_a3 Numeric.ok_00_148_a2 Numeric.ok_00_148_b4 Numeric.ok_00_148_b3 Numeric.ok_00_148_b2
private theorem mean00_149 : core data00 dataPacked00 149 = true :=
  numericU149 Numeric.ok_00_149_a4 Numeric.ok_00_149_a3 Numeric.ok_00_149_a2 Numeric.ok_00_149_b4 Numeric.ok_00_149_b3 Numeric.ok_00_149_b2
private theorem mean00_150 : core data00 dataPacked00 150 = true :=
  numericU150 Numeric.ok_00_150_a4 Numeric.ok_00_150_a3 Numeric.ok_00_150_a2 Numeric.ok_00_150_b4 Numeric.ok_00_150_b3 Numeric.ok_00_150_b2
private theorem mean00_151 : core data00 dataPacked00 151 = true :=
  numericU151 Numeric.ok_00_151_a4 Numeric.ok_00_151_a3 Numeric.ok_00_151_a2 Numeric.ok_00_151_b4 Numeric.ok_00_151_b3 Numeric.ok_00_151_b2

theorem spanE00V144 : Segment data00 dataPacked00 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean00_144)
  (single mean00_145))
  (join 146 1 1
  (single mean00_146)
  (single mean00_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean00_148)
  (single mean00_149))
  (join 150 1 1
  (single mean00_150)
  (single mean00_151))))

private theorem mean00_152 : core data00 dataPacked00 152 = true :=
  numericU152 Numeric.ok_00_152_a4 Numeric.ok_00_152_a3 Numeric.ok_00_152_a2 Numeric.ok_00_152_b4 Numeric.ok_00_152_b3 Numeric.ok_00_152_b2
private theorem mean00_153 : core data00 dataPacked00 153 = true :=
  numericU153 Numeric.ok_00_153_a4 Numeric.ok_00_153_a3 Numeric.ok_00_153_a2 Numeric.ok_00_153_b4 Numeric.ok_00_153_b3 Numeric.ok_00_153_b2
private theorem mean00_154 : core data00 dataPacked00 154 = true :=
  numericU154 Numeric.ok_00_154_a4 Numeric.ok_00_154_a3 Numeric.ok_00_154_a2 Numeric.ok_00_154_b4 Numeric.ok_00_154_b3 Numeric.ok_00_154_b2
private theorem mean00_155 : core data00 dataPacked00 155 = true :=
  numericU155 Numeric.ok_00_155_a4 Numeric.ok_00_155_a3 Numeric.ok_00_155_a2 Numeric.ok_00_155_b4 Numeric.ok_00_155_b3 Numeric.ok_00_155_b2
private theorem mean00_156 : core data00 dataPacked00 156 = true :=
  numericU156 Numeric.ok_00_156_a4 Numeric.ok_00_156_a3 Numeric.ok_00_156_a2 Numeric.ok_00_156_b4 Numeric.ok_00_156_b3 Numeric.ok_00_156_b2
private theorem mean00_157 : core data00 dataPacked00 157 = true :=
  numericU157 Numeric.ok_00_157_a4 Numeric.ok_00_157_a3 Numeric.ok_00_157_a2 Numeric.ok_00_157_b4 Numeric.ok_00_157_b3 Numeric.ok_00_157_b2
private theorem mean00_158 : core data00 dataPacked00 158 = true :=
  numericU158 Numeric.ok_00_158_a4 Numeric.ok_00_158_a3 Numeric.ok_00_158_a2 Numeric.ok_00_158_b4 Numeric.ok_00_158_b3 Numeric.ok_00_158_b2
private theorem mean00_159 : core data00 dataPacked00 159 = true :=
  numericU159 Numeric.ok_00_159_a4 Numeric.ok_00_159_a3 Numeric.ok_00_159_a2 Numeric.ok_00_159_b4 Numeric.ok_00_159_b3 Numeric.ok_00_159_b2

theorem spanE00V152 : Segment data00 dataPacked00 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean00_152)
  (single mean00_153))
  (join 154 1 1
  (single mean00_154)
  (single mean00_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean00_156)
  (single mean00_157))
  (join 158 1 1
  (single mean00_158)
  (single mean00_159))))

private theorem mean00_160 : core data00 dataPacked00 160 = true :=
  numericU160 Numeric.ok_00_160_a4 Numeric.ok_00_160_a3 Numeric.ok_00_160_a2 Numeric.ok_00_160_b4 Numeric.ok_00_160_b3 Numeric.ok_00_160_b2
private theorem mean00_161 : core data00 dataPacked00 161 = true :=
  numericU161 Numeric.ok_00_161_a4 Numeric.ok_00_161_a3 Numeric.ok_00_161_a2 Numeric.ok_00_161_b4 Numeric.ok_00_161_b3 Numeric.ok_00_161_b2
private theorem mean00_162 : core data00 dataPacked00 162 = true :=
  numericU162 Numeric.ok_00_162_a4 Numeric.ok_00_162_a3 Numeric.ok_00_162_a2 Numeric.ok_00_162_b4 Numeric.ok_00_162_b3 Numeric.ok_00_162_b2
private theorem mean00_163 : core data00 dataPacked00 163 = true :=
  numericU163 Numeric.ok_00_163_a4 Numeric.ok_00_163_a3 Numeric.ok_00_163_a2 Numeric.ok_00_163_b4 Numeric.ok_00_163_b3 Numeric.ok_00_163_b2
private theorem mean00_164 : core data00 dataPacked00 164 = true :=
  numericU164 Numeric.ok_00_164_a4 Numeric.ok_00_164_a3 Numeric.ok_00_164_a2 Numeric.ok_00_164_b4 Numeric.ok_00_164_b3 Numeric.ok_00_164_b2
private theorem mean00_165 : core data00 dataPacked00 165 = true :=
  numericU165 Numeric.ok_00_165_a4 Numeric.ok_00_165_a3 Numeric.ok_00_165_a2 Numeric.ok_00_165_b4 Numeric.ok_00_165_b3 Numeric.ok_00_165_b2
private theorem mean00_166 : core data00 dataPacked00 166 = true :=
  numericU166 Numeric.ok_00_166_a4 Numeric.ok_00_166_a3 Numeric.ok_00_166_a2 Numeric.ok_00_166_b4 Numeric.ok_00_166_b3 Numeric.ok_00_166_b2
private theorem mean00_167 : core data00 dataPacked00 167 = true :=
  numericU167 Numeric.ok_00_167_a4 Numeric.ok_00_167_a3 Numeric.ok_00_167_a2 Numeric.ok_00_167_b4 Numeric.ok_00_167_b3 Numeric.ok_00_167_b2

theorem spanE00V160 : Segment data00 dataPacked00 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean00_160)
  (single mean00_161))
  (join 162 1 1
  (single mean00_162)
  (single mean00_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean00_164)
  (single mean00_165))
  (join 166 1 1
  (single mean00_166)
  (single mean00_167))))

private theorem mean00_168 : core data00 dataPacked00 168 = true :=
  numericU168 Numeric.ok_00_168_a4 Numeric.ok_00_168_a3 Numeric.ok_00_168_a2 Numeric.ok_00_168_b4 Numeric.ok_00_168_b3 Numeric.ok_00_168_b2
private theorem mean00_169 : core data00 dataPacked00 169 = true :=
  numericU169 Numeric.ok_00_169_a4 Numeric.ok_00_169_a3 Numeric.ok_00_169_a2 Numeric.ok_00_169_b4 Numeric.ok_00_169_b3 Numeric.ok_00_169_b2
private theorem mean00_170 : core data00 dataPacked00 170 = true :=
  numericU170 Numeric.ok_00_170_a4 Numeric.ok_00_170_a3 Numeric.ok_00_170_a2 Numeric.ok_00_170_b4 Numeric.ok_00_170_b3 Numeric.ok_00_170_b2
private theorem mean00_171 : core data00 dataPacked00 171 = true :=
  numericU171 Numeric.ok_00_171_a4 Numeric.ok_00_171_a3 Numeric.ok_00_171_a2 Numeric.ok_00_171_b4 Numeric.ok_00_171_b3 Numeric.ok_00_171_b2
private theorem mean00_172 : core data00 dataPacked00 172 = true :=
  numericU172 Numeric.ok_00_172_a4 Numeric.ok_00_172_a3 Numeric.ok_00_172_a2 Numeric.ok_00_172_b4 Numeric.ok_00_172_b3 Numeric.ok_00_172_b2
private theorem mean00_173 : core data00 dataPacked00 173 = true :=
  numericU173 Numeric.ok_00_173_a4 Numeric.ok_00_173_a3 Numeric.ok_00_173_a2 Numeric.ok_00_173_b4 Numeric.ok_00_173_b3 Numeric.ok_00_173_b2
private theorem mean00_174 : core data00 dataPacked00 174 = true :=
  numericU174 Numeric.ok_00_174_a4 Numeric.ok_00_174_a3 Numeric.ok_00_174_a2 Numeric.ok_00_174_b4 Numeric.ok_00_174_b3 Numeric.ok_00_174_b2
private theorem mean00_175 : core data00 dataPacked00 175 = true :=
  numericU175 Numeric.ok_00_175_a4 Numeric.ok_00_175_a3 Numeric.ok_00_175_a2 Numeric.ok_00_175_b4 Numeric.ok_00_175_b3 Numeric.ok_00_175_b2

theorem spanE00V168 : Segment data00 dataPacked00 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean00_168)
  (single mean00_169))
  (join 170 1 1
  (single mean00_170)
  (single mean00_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean00_172)
  (single mean00_173))
  (join 174 1 1
  (single mean00_174)
  (single mean00_175))))

private theorem mean00_176 : core data00 dataPacked00 176 = true :=
  numericU176 Numeric.ok_00_176_a4 Numeric.ok_00_176_a3 Numeric.ok_00_176_a2 Numeric.ok_00_176_b4 Numeric.ok_00_176_b3 Numeric.ok_00_176_b2
private theorem mean00_177 : core data00 dataPacked00 177 = true :=
  numericU177 Numeric.ok_00_177_a4 Numeric.ok_00_177_a3 Numeric.ok_00_177_a2 Numeric.ok_00_177_b4 Numeric.ok_00_177_b3 Numeric.ok_00_177_b2
private theorem mean00_178 : core data00 dataPacked00 178 = true :=
  numericU178 Numeric.ok_00_178_a4 Numeric.ok_00_178_a3 Numeric.ok_00_178_a2 Numeric.ok_00_178_b4 Numeric.ok_00_178_b3 Numeric.ok_00_178_b2
private theorem mean00_179 : core data00 dataPacked00 179 = true :=
  numericU179 Numeric.ok_00_179_a4 Numeric.ok_00_179_a3 Numeric.ok_00_179_a2 Numeric.ok_00_179_b4 Numeric.ok_00_179_b3 Numeric.ok_00_179_b2
private theorem mean00_180 : core data00 dataPacked00 180 = true :=
  numericU180 Numeric.ok_00_180_a4 Numeric.ok_00_180_a3 Numeric.ok_00_180_a2 Numeric.ok_00_180_b4 Numeric.ok_00_180_b3 Numeric.ok_00_180_b2
private theorem mean00_181 : core data00 dataPacked00 181 = true :=
  numericU181 Numeric.ok_00_181_a4 Numeric.ok_00_181_a3 Numeric.ok_00_181_a2 Numeric.ok_00_181_b4 Numeric.ok_00_181_b3 Numeric.ok_00_181_b2
private theorem mean00_182 : core data00 dataPacked00 182 = true :=
  numericU182 Numeric.ok_00_182_a4 Numeric.ok_00_182_a3 Numeric.ok_00_182_a2 Numeric.ok_00_182_b4 Numeric.ok_00_182_b3 Numeric.ok_00_182_b2
private theorem mean00_183 : core data00 dataPacked00 183 = true :=
  numericU183 Numeric.ok_00_183_a4 Numeric.ok_00_183_a3 Numeric.ok_00_183_a2 Numeric.ok_00_183_b4 Numeric.ok_00_183_b3 Numeric.ok_00_183_b2

theorem spanE00V176 : Segment data00 dataPacked00 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean00_176)
  (single mean00_177))
  (join 178 1 1
  (single mean00_178)
  (single mean00_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean00_180)
  (single mean00_181))
  (join 182 1 1
  (single mean00_182)
  (single mean00_183))))

private theorem mean00_184 : core data00 dataPacked00 184 = true :=
  numericU184 Numeric.ok_00_184_a4 Numeric.ok_00_184_a3 Numeric.ok_00_184_a2 Numeric.ok_00_184_b4 Numeric.ok_00_184_b3 Numeric.ok_00_184_b2
private theorem mean00_185 : core data00 dataPacked00 185 = true :=
  numericU185 Numeric.ok_00_185_a4 Numeric.ok_00_185_a3 Numeric.ok_00_185_a2 Numeric.ok_00_185_b4 Numeric.ok_00_185_b3 Numeric.ok_00_185_b2
private theorem mean00_186 : core data00 dataPacked00 186 = true :=
  numericU186 Numeric.ok_00_186_a4 Numeric.ok_00_186_a3 Numeric.ok_00_186_a2 Numeric.ok_00_186_b4 Numeric.ok_00_186_b3 Numeric.ok_00_186_b2
private theorem mean00_187 : core data00 dataPacked00 187 = true :=
  numericU187 Numeric.ok_00_187_a4 Numeric.ok_00_187_a3 Numeric.ok_00_187_a2 Numeric.ok_00_187_b4 Numeric.ok_00_187_b3 Numeric.ok_00_187_b2
private theorem mean00_188 : core data00 dataPacked00 188 = true :=
  numericU188 Numeric.ok_00_188_a4 Numeric.ok_00_188_a3 Numeric.ok_00_188_a2 Numeric.ok_00_188_b4 Numeric.ok_00_188_b3 Numeric.ok_00_188_b2
private theorem mean00_189 : core data00 dataPacked00 189 = true :=
  numericU189 Numeric.ok_00_189_a4 Numeric.ok_00_189_a3 Numeric.ok_00_189_a2 Numeric.ok_00_189_b4 Numeric.ok_00_189_b3 Numeric.ok_00_189_b2
private theorem mean00_190 : core data00 dataPacked00 190 = true :=
  numericU190 Numeric.ok_00_190_a4 Numeric.ok_00_190_a3 Numeric.ok_00_190_a2 Numeric.ok_00_190_b4 Numeric.ok_00_190_b3 Numeric.ok_00_190_b2
private theorem mean00_191 : core data00 dataPacked00 191 = true :=
  numericU191 Numeric.ok_00_191_a4 Numeric.ok_00_191_a3 Numeric.ok_00_191_a2 Numeric.ok_00_191_b4 Numeric.ok_00_191_b3 Numeric.ok_00_191_b2

theorem spanE00V184 : Segment data00 dataPacked00 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean00_184)
  (single mean00_185))
  (join 186 1 1
  (single mean00_186)
  (single mean00_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean00_188)
  (single mean00_189))
  (join 190 1 1
  (single mean00_190)
  (single mean00_191))))

private theorem mean00_192 : core data00 dataPacked00 192 = true :=
  numericU192 Numeric.ok_00_192_a4 Numeric.ok_00_192_a3 Numeric.ok_00_192_a2 Numeric.ok_00_192_b4 Numeric.ok_00_192_b3 Numeric.ok_00_192_b2
private theorem mean00_193 : core data00 dataPacked00 193 = true :=
  numericU193 Numeric.ok_00_193_a4 Numeric.ok_00_193_a3 Numeric.ok_00_193_a2 Numeric.ok_00_193_b4 Numeric.ok_00_193_b3 Numeric.ok_00_193_b2
private theorem mean00_194 : core data00 dataPacked00 194 = true :=
  numericU194 Numeric.ok_00_194_a4 Numeric.ok_00_194_a3 Numeric.ok_00_194_a2 Numeric.ok_00_194_b4 Numeric.ok_00_194_b3 Numeric.ok_00_194_b2
private theorem mean00_195 : core data00 dataPacked00 195 = true :=
  numericU195 Numeric.ok_00_195_a4 Numeric.ok_00_195_a3 Numeric.ok_00_195_a2 Numeric.ok_00_195_b4 Numeric.ok_00_195_b3 Numeric.ok_00_195_b2
private theorem mean00_196 : core data00 dataPacked00 196 = true :=
  numericU196 Numeric.ok_00_196_a4 Numeric.ok_00_196_a3 Numeric.ok_00_196_a2 Numeric.ok_00_196_b4 Numeric.ok_00_196_b3 Numeric.ok_00_196_b2
private theorem mean00_197 : core data00 dataPacked00 197 = true :=
  numericU197 Numeric.ok_00_197_a4 Numeric.ok_00_197_a3 Numeric.ok_00_197_a2 Numeric.ok_00_197_b4 Numeric.ok_00_197_b3 Numeric.ok_00_197_b2
private theorem mean00_198 : core data00 dataPacked00 198 = true :=
  numericU198 Numeric.ok_00_198_a4 Numeric.ok_00_198_a3 Numeric.ok_00_198_a2 Numeric.ok_00_198_b4 Numeric.ok_00_198_b3 Numeric.ok_00_198_b2
private theorem mean00_199 : core data00 dataPacked00 199 = true :=
  numericU199 Numeric.ok_00_199_a4 Numeric.ok_00_199_a3 Numeric.ok_00_199_a2 Numeric.ok_00_199_b4 Numeric.ok_00_199_b3 Numeric.ok_00_199_b2

theorem spanE00V192 : Segment data00 dataPacked00 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean00_192)
  (single mean00_193))
  (join 194 1 1
  (single mean00_194)
  (single mean00_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean00_196)
  (single mean00_197))
  (join 198 1 1
  (single mean00_198)
  (single mean00_199))))

private theorem mean00_200 : core data00 dataPacked00 200 = true :=
  numericU200 Numeric.ok_00_200_a4 Numeric.ok_00_200_a3 Numeric.ok_00_200_b4 Numeric.ok_00_200_b3
private theorem mean00_201 : core data00 dataPacked00 201 = true :=
  numericU201 Numeric.ok_00_201_a4 Numeric.ok_00_201_a3 Numeric.ok_00_201_b4 Numeric.ok_00_201_b3
private theorem mean00_202 : core data00 dataPacked00 202 = true :=
  numericU202 Numeric.ok_00_202_a4 Numeric.ok_00_202_a3 Numeric.ok_00_202_b4 Numeric.ok_00_202_b3
private theorem mean00_203 : core data00 dataPacked00 203 = true :=
  numericU203 Numeric.ok_00_203_a4 Numeric.ok_00_203_a3 Numeric.ok_00_203_b4 Numeric.ok_00_203_b3
private theorem mean00_204 : core data00 dataPacked00 204 = true :=
  numericU204 Numeric.ok_00_204_a4 Numeric.ok_00_204_a3 Numeric.ok_00_204_b4 Numeric.ok_00_204_b3
private theorem mean00_205 : core data00 dataPacked00 205 = true :=
  numericU205 Numeric.ok_00_205_a4 Numeric.ok_00_205_a3 Numeric.ok_00_205_b4 Numeric.ok_00_205_b3
private theorem mean00_206 : core data00 dataPacked00 206 = true :=
  numericU206 Numeric.ok_00_206_a4 Numeric.ok_00_206_a3 Numeric.ok_00_206_b4 Numeric.ok_00_206_b3
private theorem mean00_207 : core data00 dataPacked00 207 = true :=
  numericU207 Numeric.ok_00_207_a4 Numeric.ok_00_207_a3 Numeric.ok_00_207_b4 Numeric.ok_00_207_b3

theorem spanE00V200 : Segment data00 dataPacked00 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean00_200)
  (single mean00_201))
  (join 202 1 1
  (single mean00_202)
  (single mean00_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean00_204)
  (single mean00_205))
  (join 206 1 1
  (single mean00_206)
  (single mean00_207))))

private theorem mean00_208 : core data00 dataPacked00 208 = true :=
  numericU208 Numeric.ok_00_208_a4 Numeric.ok_00_208_a3 Numeric.ok_00_208_b4 Numeric.ok_00_208_b3
private theorem mean00_209 : core data00 dataPacked00 209 = true :=
  numericU209 Numeric.ok_00_209_a4 Numeric.ok_00_209_a3 Numeric.ok_00_209_b4 Numeric.ok_00_209_b3
private theorem mean00_210 : core data00 dataPacked00 210 = true :=
  numericU210 Numeric.ok_00_210_a4 Numeric.ok_00_210_a3 Numeric.ok_00_210_b4 Numeric.ok_00_210_b3
private theorem mean00_211 : core data00 dataPacked00 211 = true :=
  numericU211 Numeric.ok_00_211_a4 Numeric.ok_00_211_a3 Numeric.ok_00_211_b4 Numeric.ok_00_211_b3
private theorem mean00_212 : core data00 dataPacked00 212 = true :=
  numericU212 Numeric.ok_00_212_a4 Numeric.ok_00_212_a3 Numeric.ok_00_212_b4 Numeric.ok_00_212_b3
private theorem mean00_213 : core data00 dataPacked00 213 = true :=
  numericU213 Numeric.ok_00_213_a4 Numeric.ok_00_213_a3 Numeric.ok_00_213_b4 Numeric.ok_00_213_b3
private theorem mean00_214 : core data00 dataPacked00 214 = true :=
  numericU214 Numeric.ok_00_214_a4 Numeric.ok_00_214_a3 Numeric.ok_00_214_b4 Numeric.ok_00_214_b3
private theorem mean00_215 : core data00 dataPacked00 215 = true :=
  numericU215 Numeric.ok_00_215_a4 Numeric.ok_00_215_a3 Numeric.ok_00_215_b4 Numeric.ok_00_215_b3

theorem spanE00V208 : Segment data00 dataPacked00 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean00_208)
  (single mean00_209))
  (join 210 1 1
  (single mean00_210)
  (single mean00_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean00_212)
  (single mean00_213))
  (join 214 1 1
  (single mean00_214)
  (single mean00_215))))

private theorem mean00_216 : core data00 dataPacked00 216 = true :=
  numericU216 Numeric.ok_00_216_a4 Numeric.ok_00_216_a3 Numeric.ok_00_216_b4 Numeric.ok_00_216_b3
private theorem mean00_217 : core data00 dataPacked00 217 = true :=
  numericU217 Numeric.ok_00_217_a4 Numeric.ok_00_217_a3 Numeric.ok_00_217_b4 Numeric.ok_00_217_b3
private theorem mean00_218 : core data00 dataPacked00 218 = true :=
  numericU218 Numeric.ok_00_218_a4 Numeric.ok_00_218_a3 Numeric.ok_00_218_b4 Numeric.ok_00_218_b3
private theorem mean00_219 : core data00 dataPacked00 219 = true :=
  numericU219 Numeric.ok_00_219_a4 Numeric.ok_00_219_a3 Numeric.ok_00_219_b4 Numeric.ok_00_219_b3
private theorem mean00_220 : core data00 dataPacked00 220 = true :=
  numericU220 Numeric.ok_00_220_a4 Numeric.ok_00_220_a3 Numeric.ok_00_220_b4 Numeric.ok_00_220_b3
private theorem mean00_221 : core data00 dataPacked00 221 = true :=
  numericU221 Numeric.ok_00_221_a4 Numeric.ok_00_221_a3 Numeric.ok_00_221_b4 Numeric.ok_00_221_b3
private theorem mean00_222 : core data00 dataPacked00 222 = true :=
  numericU222 Numeric.ok_00_222_a4 Numeric.ok_00_222_a3 Numeric.ok_00_222_b4 Numeric.ok_00_222_b3
private theorem mean00_223 : core data00 dataPacked00 223 = true :=
  numericU223 Numeric.ok_00_223_a4 Numeric.ok_00_223_a3 Numeric.ok_00_223_b4 Numeric.ok_00_223_b3

theorem spanE00V216 : Segment data00 dataPacked00 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean00_216)
  (single mean00_217))
  (join 218 1 1
  (single mean00_218)
  (single mean00_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean00_220)
  (single mean00_221))
  (join 222 1 1
  (single mean00_222)
  (single mean00_223))))

private theorem mean00_224 : core data00 dataPacked00 224 = true :=
  numericU224 Numeric.ok_00_224_a4 Numeric.ok_00_224_a3 Numeric.ok_00_224_b4 Numeric.ok_00_224_b3
private theorem mean00_225 : core data00 dataPacked00 225 = true :=
  numericU225 Numeric.ok_00_225_a4 Numeric.ok_00_225_a3 Numeric.ok_00_225_b4 Numeric.ok_00_225_b3
private theorem mean00_226 : core data00 dataPacked00 226 = true :=
  numericU226 Numeric.ok_00_226_a4 Numeric.ok_00_226_a3 Numeric.ok_00_226_b4 Numeric.ok_00_226_b3
private theorem mean00_227 : core data00 dataPacked00 227 = true :=
  numericU227 Numeric.ok_00_227_a4 Numeric.ok_00_227_a3 Numeric.ok_00_227_b4 Numeric.ok_00_227_b3
private theorem mean00_228 : core data00 dataPacked00 228 = true :=
  numericU228 Numeric.ok_00_228_a4 Numeric.ok_00_228_a3 Numeric.ok_00_228_b4 Numeric.ok_00_228_b3
private theorem mean00_229 : core data00 dataPacked00 229 = true :=
  numericU229 Numeric.ok_00_229_a4 Numeric.ok_00_229_a3 Numeric.ok_00_229_b4 Numeric.ok_00_229_b3
private theorem mean00_230 : core data00 dataPacked00 230 = true :=
  numericU230 Numeric.ok_00_230_a4 Numeric.ok_00_230_a3 Numeric.ok_00_230_b4 Numeric.ok_00_230_b3
private theorem mean00_231 : core data00 dataPacked00 231 = true :=
  numericU231 Numeric.ok_00_231_a4 Numeric.ok_00_231_a3 Numeric.ok_00_231_b4 Numeric.ok_00_231_b3

theorem spanE00V224 : Segment data00 dataPacked00 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean00_224)
  (single mean00_225))
  (join 226 1 1
  (single mean00_226)
  (single mean00_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean00_228)
  (single mean00_229))
  (join 230 1 1
  (single mean00_230)
  (single mean00_231))))

private theorem mean00_232 : core data00 dataPacked00 232 = true :=
  numericU232 Numeric.ok_00_232_a4 Numeric.ok_00_232_a3 Numeric.ok_00_232_b4 Numeric.ok_00_232_b3
private theorem mean00_233 : core data00 dataPacked00 233 = true :=
  numericU233 Numeric.ok_00_233_a4 Numeric.ok_00_233_a3 Numeric.ok_00_233_b4 Numeric.ok_00_233_b3
private theorem mean00_234 : core data00 dataPacked00 234 = true :=
  numericU234 Numeric.ok_00_234_a4 Numeric.ok_00_234_a3 Numeric.ok_00_234_b4 Numeric.ok_00_234_b3
private theorem mean00_235 : core data00 dataPacked00 235 = true :=
  numericU235 Numeric.ok_00_235_a4 Numeric.ok_00_235_a3 Numeric.ok_00_235_b4 Numeric.ok_00_235_b3
private theorem mean00_236 : core data00 dataPacked00 236 = true :=
  numericU236 Numeric.ok_00_236_a4 Numeric.ok_00_236_a3 Numeric.ok_00_236_b4 Numeric.ok_00_236_b3
private theorem mean00_237 : core data00 dataPacked00 237 = true :=
  numericU237 Numeric.ok_00_237_a4 Numeric.ok_00_237_a3 Numeric.ok_00_237_b4 Numeric.ok_00_237_b3
private theorem mean00_238 : core data00 dataPacked00 238 = true :=
  numericU238 Numeric.ok_00_238_a4 Numeric.ok_00_238_a3 Numeric.ok_00_238_b4 Numeric.ok_00_238_b3
private theorem mean00_239 : core data00 dataPacked00 239 = true :=
  numericU239 Numeric.ok_00_239_a4 Numeric.ok_00_239_a3 Numeric.ok_00_239_b4 Numeric.ok_00_239_b3

theorem spanE00V232 : Segment data00 dataPacked00 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean00_232)
  (single mean00_233))
  (join 234 1 1
  (single mean00_234)
  (single mean00_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean00_236)
  (single mean00_237))
  (join 238 1 1
  (single mean00_238)
  (single mean00_239))))


end Reservations.Exterior.CertKernel.Ultra
