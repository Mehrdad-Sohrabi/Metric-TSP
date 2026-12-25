import Reservations.UltraData12
import Reservations.TestU080
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E12V112
import Reservations.Numeric.E12V120
import Reservations.Numeric.E12V128
import Reservations.Numeric.E12V136
import Reservations.Numeric.E12V144
import Reservations.Numeric.E12V152
import Reservations.Numeric.E12V160
import Reservations.Numeric.E12V168
import Reservations.Numeric.E12V176
import Reservations.Numeric.E12V184
import Reservations.Numeric.E12V192
import Reservations.Numeric.E12V200
import Reservations.Numeric.E12V208
import Reservations.Numeric.E12V216
import Reservations.Numeric.E12V224
import Reservations.Numeric.E12V232
import Reservations.Numeric.E12V240
import Reservations.Numeric.E12V248
import Reservations.Numeric.E12V256
import Reservations.Numeric.E12V264
import Reservations.Numeric.E12V272
import Reservations.Numeric.E12V280
import Reservations.Numeric.E12V288
import Reservations.Numeric.E12V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean12_112 : core data12 dataPacked12 112 = true :=
  numericU112 Numeric.ok_12_112_a4 Numeric.ok_12_112_a3 Numeric.ok_12_112_a2 Numeric.ok_12_112_b4 Numeric.ok_12_112_b3 Numeric.ok_12_112_b2
private theorem mean12_113 : core data12 dataPacked12 113 = true :=
  numericU113 Numeric.ok_12_113_a4 Numeric.ok_12_113_a3 Numeric.ok_12_113_a2 Numeric.ok_12_113_b4 Numeric.ok_12_113_b3 Numeric.ok_12_113_b2
private theorem mean12_114 : core data12 dataPacked12 114 = true :=
  numericU114 Numeric.ok_12_114_a4 Numeric.ok_12_114_a3 Numeric.ok_12_114_a2 Numeric.ok_12_114_b4 Numeric.ok_12_114_b3 Numeric.ok_12_114_b2
private theorem mean12_115 : core data12 dataPacked12 115 = true :=
  numericU115 Numeric.ok_12_115_a4 Numeric.ok_12_115_a3 Numeric.ok_12_115_a2 Numeric.ok_12_115_b4 Numeric.ok_12_115_b3 Numeric.ok_12_115_b2
private theorem mean12_116 : core data12 dataPacked12 116 = true :=
  numericU116 Numeric.ok_12_116_a4 Numeric.ok_12_116_a3 Numeric.ok_12_116_a2 Numeric.ok_12_116_b4 Numeric.ok_12_116_b3 Numeric.ok_12_116_b2
private theorem mean12_117 : core data12 dataPacked12 117 = true :=
  numericU117 Numeric.ok_12_117_a4 Numeric.ok_12_117_a3 Numeric.ok_12_117_a2 Numeric.ok_12_117_b4 Numeric.ok_12_117_b3 Numeric.ok_12_117_b2
private theorem mean12_118 : core data12 dataPacked12 118 = true :=
  numericU118 Numeric.ok_12_118_a4 Numeric.ok_12_118_a3 Numeric.ok_12_118_a2 Numeric.ok_12_118_b4 Numeric.ok_12_118_b3 Numeric.ok_12_118_b2
private theorem mean12_119 : core data12 dataPacked12 119 = true :=
  numericU119 Numeric.ok_12_119_a4 Numeric.ok_12_119_a3 Numeric.ok_12_119_a2 Numeric.ok_12_119_b4 Numeric.ok_12_119_b3 Numeric.ok_12_119_b2

theorem spanE12V112 : Segment data12 dataPacked12 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean12_112)
  (single mean12_113))
  (join 114 1 1
  (single mean12_114)
  (single mean12_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean12_116)
  (single mean12_117))
  (join 118 1 1
  (single mean12_118)
  (single mean12_119))))

private theorem mean12_120 : core data12 dataPacked12 120 = true :=
  numericU120 Numeric.ok_12_120_a4 Numeric.ok_12_120_a3 Numeric.ok_12_120_a2 Numeric.ok_12_120_b4 Numeric.ok_12_120_b3 Numeric.ok_12_120_b2
private theorem mean12_121 : core data12 dataPacked12 121 = true :=
  numericU121 Numeric.ok_12_121_a4 Numeric.ok_12_121_a3 Numeric.ok_12_121_a2 Numeric.ok_12_121_b4 Numeric.ok_12_121_b3 Numeric.ok_12_121_b2
private theorem mean12_122 : core data12 dataPacked12 122 = true :=
  numericU122 Numeric.ok_12_122_a4 Numeric.ok_12_122_a3 Numeric.ok_12_122_a2 Numeric.ok_12_122_b4 Numeric.ok_12_122_b3 Numeric.ok_12_122_b2
private theorem mean12_123 : core data12 dataPacked12 123 = true :=
  numericU123 Numeric.ok_12_123_a4 Numeric.ok_12_123_a3 Numeric.ok_12_123_a2 Numeric.ok_12_123_b4 Numeric.ok_12_123_b3 Numeric.ok_12_123_b2
private theorem mean12_124 : core data12 dataPacked12 124 = true :=
  numericU124 Numeric.ok_12_124_a4 Numeric.ok_12_124_a3 Numeric.ok_12_124_a2 Numeric.ok_12_124_b4 Numeric.ok_12_124_b3 Numeric.ok_12_124_b2
private theorem mean12_125 : core data12 dataPacked12 125 = true :=
  numericU125 Numeric.ok_12_125_a4 Numeric.ok_12_125_a3 Numeric.ok_12_125_a2 Numeric.ok_12_125_b4 Numeric.ok_12_125_b3 Numeric.ok_12_125_b2
private theorem mean12_126 : core data12 dataPacked12 126 = true :=
  numericU126 Numeric.ok_12_126_a4 Numeric.ok_12_126_a3 Numeric.ok_12_126_a2 Numeric.ok_12_126_b4 Numeric.ok_12_126_b3 Numeric.ok_12_126_b2
private theorem mean12_127 : core data12 dataPacked12 127 = true :=
  numericU127 Numeric.ok_12_127_a4 Numeric.ok_12_127_a3 Numeric.ok_12_127_a2 Numeric.ok_12_127_b4 Numeric.ok_12_127_b3 Numeric.ok_12_127_b2

theorem spanE12V120 : Segment data12 dataPacked12 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean12_120)
  (single mean12_121))
  (join 122 1 1
  (single mean12_122)
  (single mean12_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean12_124)
  (single mean12_125))
  (join 126 1 1
  (single mean12_126)
  (single mean12_127))))

private theorem mean12_128 : core data12 dataPacked12 128 = true :=
  numericU128 Numeric.ok_12_128_a4 Numeric.ok_12_128_a3 Numeric.ok_12_128_a2 Numeric.ok_12_128_b4 Numeric.ok_12_128_b3 Numeric.ok_12_128_b2
private theorem mean12_129 : core data12 dataPacked12 129 = true :=
  numericU129 Numeric.ok_12_129_a4 Numeric.ok_12_129_a3 Numeric.ok_12_129_a2 Numeric.ok_12_129_b4 Numeric.ok_12_129_b3 Numeric.ok_12_129_b2
private theorem mean12_130 : core data12 dataPacked12 130 = true :=
  numericU130 Numeric.ok_12_130_a4 Numeric.ok_12_130_a3 Numeric.ok_12_130_a2 Numeric.ok_12_130_b4 Numeric.ok_12_130_b3 Numeric.ok_12_130_b2
private theorem mean12_131 : core data12 dataPacked12 131 = true :=
  numericU131 Numeric.ok_12_131_a4 Numeric.ok_12_131_a3 Numeric.ok_12_131_a2 Numeric.ok_12_131_b4 Numeric.ok_12_131_b3 Numeric.ok_12_131_b2
private theorem mean12_132 : core data12 dataPacked12 132 = true :=
  numericU132 Numeric.ok_12_132_a4 Numeric.ok_12_132_a3 Numeric.ok_12_132_a2 Numeric.ok_12_132_b4 Numeric.ok_12_132_b3 Numeric.ok_12_132_b2
private theorem mean12_133 : core data12 dataPacked12 133 = true :=
  numericU133 Numeric.ok_12_133_a4 Numeric.ok_12_133_a3 Numeric.ok_12_133_a2 Numeric.ok_12_133_b4 Numeric.ok_12_133_b3 Numeric.ok_12_133_b2
private theorem mean12_134 : core data12 dataPacked12 134 = true :=
  numericU134 Numeric.ok_12_134_a4 Numeric.ok_12_134_a3 Numeric.ok_12_134_a2 Numeric.ok_12_134_b4 Numeric.ok_12_134_b3 Numeric.ok_12_134_b2
private theorem mean12_135 : core data12 dataPacked12 135 = true :=
  numericU135 Numeric.ok_12_135_a4 Numeric.ok_12_135_a3 Numeric.ok_12_135_a2 Numeric.ok_12_135_b4 Numeric.ok_12_135_b3 Numeric.ok_12_135_b2

theorem spanE12V128 : Segment data12 dataPacked12 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean12_128)
  (single mean12_129))
  (join 130 1 1
  (single mean12_130)
  (single mean12_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean12_132)
  (single mean12_133))
  (join 134 1 1
  (single mean12_134)
  (single mean12_135))))

private theorem mean12_136 : core data12 dataPacked12 136 = true :=
  numericU136 Numeric.ok_12_136_a4 Numeric.ok_12_136_a3 Numeric.ok_12_136_a2 Numeric.ok_12_136_b4 Numeric.ok_12_136_b3 Numeric.ok_12_136_b2
private theorem mean12_137 : core data12 dataPacked12 137 = true :=
  numericU137 Numeric.ok_12_137_a4 Numeric.ok_12_137_a3 Numeric.ok_12_137_a2 Numeric.ok_12_137_b4 Numeric.ok_12_137_b3 Numeric.ok_12_137_b2
private theorem mean12_138 : core data12 dataPacked12 138 = true :=
  numericU138 Numeric.ok_12_138_a4 Numeric.ok_12_138_a3 Numeric.ok_12_138_a2 Numeric.ok_12_138_b4 Numeric.ok_12_138_b3 Numeric.ok_12_138_b2
private theorem mean12_139 : core data12 dataPacked12 139 = true :=
  numericU139 Numeric.ok_12_139_a4 Numeric.ok_12_139_a3 Numeric.ok_12_139_a2 Numeric.ok_12_139_b4 Numeric.ok_12_139_b3 Numeric.ok_12_139_b2
private theorem mean12_140 : core data12 dataPacked12 140 = true :=
  numericU140 Numeric.ok_12_140_a4 Numeric.ok_12_140_a3 Numeric.ok_12_140_a2 Numeric.ok_12_140_b4 Numeric.ok_12_140_b3 Numeric.ok_12_140_b2
private theorem mean12_141 : core data12 dataPacked12 141 = true :=
  numericU141 Numeric.ok_12_141_a4 Numeric.ok_12_141_a3 Numeric.ok_12_141_a2 Numeric.ok_12_141_b4 Numeric.ok_12_141_b3 Numeric.ok_12_141_b2
private theorem mean12_142 : core data12 dataPacked12 142 = true :=
  numericU142 Numeric.ok_12_142_a4 Numeric.ok_12_142_a3 Numeric.ok_12_142_a2 Numeric.ok_12_142_b4 Numeric.ok_12_142_b3 Numeric.ok_12_142_b2
private theorem mean12_143 : core data12 dataPacked12 143 = true :=
  numericU143 Numeric.ok_12_143_a4 Numeric.ok_12_143_a3 Numeric.ok_12_143_a2 Numeric.ok_12_143_b4 Numeric.ok_12_143_b3 Numeric.ok_12_143_b2

theorem spanE12V136 : Segment data12 dataPacked12 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean12_136)
  (single mean12_137))
  (join 138 1 1
  (single mean12_138)
  (single mean12_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean12_140)
  (single mean12_141))
  (join 142 1 1
  (single mean12_142)
  (single mean12_143))))

private theorem mean12_144 : core data12 dataPacked12 144 = true :=
  numericU144 Numeric.ok_12_144_a4 Numeric.ok_12_144_a3 Numeric.ok_12_144_a2 Numeric.ok_12_144_b4 Numeric.ok_12_144_b3 Numeric.ok_12_144_b2
private theorem mean12_145 : core data12 dataPacked12 145 = true :=
  numericU145 Numeric.ok_12_145_a4 Numeric.ok_12_145_a3 Numeric.ok_12_145_a2 Numeric.ok_12_145_b4 Numeric.ok_12_145_b3 Numeric.ok_12_145_b2
private theorem mean12_146 : core data12 dataPacked12 146 = true :=
  numericU146 Numeric.ok_12_146_a4 Numeric.ok_12_146_a3 Numeric.ok_12_146_a2 Numeric.ok_12_146_b4 Numeric.ok_12_146_b3 Numeric.ok_12_146_b2
private theorem mean12_147 : core data12 dataPacked12 147 = true :=
  numericU147 Numeric.ok_12_147_a4 Numeric.ok_12_147_a3 Numeric.ok_12_147_a2 Numeric.ok_12_147_b4 Numeric.ok_12_147_b3 Numeric.ok_12_147_b2
private theorem mean12_148 : core data12 dataPacked12 148 = true :=
  numericU148 Numeric.ok_12_148_a4 Numeric.ok_12_148_a3 Numeric.ok_12_148_a2 Numeric.ok_12_148_b4 Numeric.ok_12_148_b3 Numeric.ok_12_148_b2
private theorem mean12_149 : core data12 dataPacked12 149 = true :=
  numericU149 Numeric.ok_12_149_a4 Numeric.ok_12_149_a3 Numeric.ok_12_149_a2 Numeric.ok_12_149_b4 Numeric.ok_12_149_b3 Numeric.ok_12_149_b2
private theorem mean12_150 : core data12 dataPacked12 150 = true :=
  numericU150 Numeric.ok_12_150_a4 Numeric.ok_12_150_a3 Numeric.ok_12_150_a2 Numeric.ok_12_150_b4 Numeric.ok_12_150_b3 Numeric.ok_12_150_b2
private theorem mean12_151 : core data12 dataPacked12 151 = true :=
  numericU151 Numeric.ok_12_151_a4 Numeric.ok_12_151_a3 Numeric.ok_12_151_a2 Numeric.ok_12_151_b4 Numeric.ok_12_151_b3 Numeric.ok_12_151_b2

theorem spanE12V144 : Segment data12 dataPacked12 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean12_144)
  (single mean12_145))
  (join 146 1 1
  (single mean12_146)
  (single mean12_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean12_148)
  (single mean12_149))
  (join 150 1 1
  (single mean12_150)
  (single mean12_151))))

private theorem mean12_152 : core data12 dataPacked12 152 = true :=
  numericU152 Numeric.ok_12_152_a4 Numeric.ok_12_152_a3 Numeric.ok_12_152_a2 Numeric.ok_12_152_b4 Numeric.ok_12_152_b3 Numeric.ok_12_152_b2
private theorem mean12_153 : core data12 dataPacked12 153 = true :=
  numericU153 Numeric.ok_12_153_a4 Numeric.ok_12_153_a3 Numeric.ok_12_153_a2 Numeric.ok_12_153_b4 Numeric.ok_12_153_b3 Numeric.ok_12_153_b2
private theorem mean12_154 : core data12 dataPacked12 154 = true :=
  numericU154 Numeric.ok_12_154_a4 Numeric.ok_12_154_a3 Numeric.ok_12_154_a2 Numeric.ok_12_154_b4 Numeric.ok_12_154_b3 Numeric.ok_12_154_b2
private theorem mean12_155 : core data12 dataPacked12 155 = true :=
  numericU155 Numeric.ok_12_155_a4 Numeric.ok_12_155_a3 Numeric.ok_12_155_a2 Numeric.ok_12_155_b4 Numeric.ok_12_155_b3 Numeric.ok_12_155_b2
private theorem mean12_156 : core data12 dataPacked12 156 = true :=
  numericU156 Numeric.ok_12_156_a4 Numeric.ok_12_156_a3 Numeric.ok_12_156_a2 Numeric.ok_12_156_b4 Numeric.ok_12_156_b3 Numeric.ok_12_156_b2
private theorem mean12_157 : core data12 dataPacked12 157 = true :=
  numericU157 Numeric.ok_12_157_a4 Numeric.ok_12_157_a3 Numeric.ok_12_157_a2 Numeric.ok_12_157_b4 Numeric.ok_12_157_b3 Numeric.ok_12_157_b2
private theorem mean12_158 : core data12 dataPacked12 158 = true :=
  numericU158 Numeric.ok_12_158_a4 Numeric.ok_12_158_a3 Numeric.ok_12_158_a2 Numeric.ok_12_158_b4 Numeric.ok_12_158_b3 Numeric.ok_12_158_b2
private theorem mean12_159 : core data12 dataPacked12 159 = true :=
  numericU159 Numeric.ok_12_159_a4 Numeric.ok_12_159_a3 Numeric.ok_12_159_a2 Numeric.ok_12_159_b4 Numeric.ok_12_159_b3 Numeric.ok_12_159_b2

theorem spanE12V152 : Segment data12 dataPacked12 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean12_152)
  (single mean12_153))
  (join 154 1 1
  (single mean12_154)
  (single mean12_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean12_156)
  (single mean12_157))
  (join 158 1 1
  (single mean12_158)
  (single mean12_159))))

private theorem mean12_160 : core data12 dataPacked12 160 = true :=
  numericU160 Numeric.ok_12_160_a4 Numeric.ok_12_160_a3 Numeric.ok_12_160_a2 Numeric.ok_12_160_b4 Numeric.ok_12_160_b3 Numeric.ok_12_160_b2
private theorem mean12_161 : core data12 dataPacked12 161 = true :=
  numericU161 Numeric.ok_12_161_a4 Numeric.ok_12_161_a3 Numeric.ok_12_161_a2 Numeric.ok_12_161_b4 Numeric.ok_12_161_b3 Numeric.ok_12_161_b2
private theorem mean12_162 : core data12 dataPacked12 162 = true :=
  numericU162 Numeric.ok_12_162_a4 Numeric.ok_12_162_a3 Numeric.ok_12_162_a2 Numeric.ok_12_162_b4 Numeric.ok_12_162_b3 Numeric.ok_12_162_b2
private theorem mean12_163 : core data12 dataPacked12 163 = true :=
  numericU163 Numeric.ok_12_163_a4 Numeric.ok_12_163_a3 Numeric.ok_12_163_a2 Numeric.ok_12_163_b4 Numeric.ok_12_163_b3 Numeric.ok_12_163_b2
private theorem mean12_164 : core data12 dataPacked12 164 = true :=
  numericU164 Numeric.ok_12_164_a4 Numeric.ok_12_164_a3 Numeric.ok_12_164_a2 Numeric.ok_12_164_b4 Numeric.ok_12_164_b3 Numeric.ok_12_164_b2
private theorem mean12_165 : core data12 dataPacked12 165 = true :=
  numericU165 Numeric.ok_12_165_a4 Numeric.ok_12_165_a3 Numeric.ok_12_165_a2 Numeric.ok_12_165_b4 Numeric.ok_12_165_b3 Numeric.ok_12_165_b2
private theorem mean12_166 : core data12 dataPacked12 166 = true :=
  numericU166 Numeric.ok_12_166_a4 Numeric.ok_12_166_a3 Numeric.ok_12_166_a2 Numeric.ok_12_166_b4 Numeric.ok_12_166_b3 Numeric.ok_12_166_b2
private theorem mean12_167 : core data12 dataPacked12 167 = true :=
  numericU167 Numeric.ok_12_167_a4 Numeric.ok_12_167_a3 Numeric.ok_12_167_a2 Numeric.ok_12_167_b4 Numeric.ok_12_167_b3 Numeric.ok_12_167_b2

theorem spanE12V160 : Segment data12 dataPacked12 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean12_160)
  (single mean12_161))
  (join 162 1 1
  (single mean12_162)
  (single mean12_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean12_164)
  (single mean12_165))
  (join 166 1 1
  (single mean12_166)
  (single mean12_167))))

private theorem mean12_168 : core data12 dataPacked12 168 = true :=
  numericU168 Numeric.ok_12_168_a4 Numeric.ok_12_168_a3 Numeric.ok_12_168_a2 Numeric.ok_12_168_b4 Numeric.ok_12_168_b3 Numeric.ok_12_168_b2
private theorem mean12_169 : core data12 dataPacked12 169 = true :=
  numericU169 Numeric.ok_12_169_a4 Numeric.ok_12_169_a3 Numeric.ok_12_169_a2 Numeric.ok_12_169_b4 Numeric.ok_12_169_b3 Numeric.ok_12_169_b2
private theorem mean12_170 : core data12 dataPacked12 170 = true :=
  numericU170 Numeric.ok_12_170_a4 Numeric.ok_12_170_a3 Numeric.ok_12_170_a2 Numeric.ok_12_170_b4 Numeric.ok_12_170_b3 Numeric.ok_12_170_b2
private theorem mean12_171 : core data12 dataPacked12 171 = true :=
  numericU171 Numeric.ok_12_171_a4 Numeric.ok_12_171_a3 Numeric.ok_12_171_a2 Numeric.ok_12_171_b4 Numeric.ok_12_171_b3 Numeric.ok_12_171_b2
private theorem mean12_172 : core data12 dataPacked12 172 = true :=
  numericU172 Numeric.ok_12_172_a4 Numeric.ok_12_172_a3 Numeric.ok_12_172_a2 Numeric.ok_12_172_b4 Numeric.ok_12_172_b3 Numeric.ok_12_172_b2
private theorem mean12_173 : core data12 dataPacked12 173 = true :=
  numericU173 Numeric.ok_12_173_a4 Numeric.ok_12_173_a3 Numeric.ok_12_173_a2 Numeric.ok_12_173_b4 Numeric.ok_12_173_b3 Numeric.ok_12_173_b2
private theorem mean12_174 : core data12 dataPacked12 174 = true :=
  numericU174 Numeric.ok_12_174_a4 Numeric.ok_12_174_a3 Numeric.ok_12_174_a2 Numeric.ok_12_174_b4 Numeric.ok_12_174_b3 Numeric.ok_12_174_b2
private theorem mean12_175 : core data12 dataPacked12 175 = true :=
  numericU175 Numeric.ok_12_175_a4 Numeric.ok_12_175_a3 Numeric.ok_12_175_a2 Numeric.ok_12_175_b4 Numeric.ok_12_175_b3 Numeric.ok_12_175_b2

theorem spanE12V168 : Segment data12 dataPacked12 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean12_168)
  (single mean12_169))
  (join 170 1 1
  (single mean12_170)
  (single mean12_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean12_172)
  (single mean12_173))
  (join 174 1 1
  (single mean12_174)
  (single mean12_175))))

private theorem mean12_176 : core data12 dataPacked12 176 = true :=
  numericU176 Numeric.ok_12_176_a4 Numeric.ok_12_176_a3 Numeric.ok_12_176_a2 Numeric.ok_12_176_b4 Numeric.ok_12_176_b3 Numeric.ok_12_176_b2
private theorem mean12_177 : core data12 dataPacked12 177 = true :=
  numericU177 Numeric.ok_12_177_a4 Numeric.ok_12_177_a3 Numeric.ok_12_177_a2 Numeric.ok_12_177_b4 Numeric.ok_12_177_b3 Numeric.ok_12_177_b2
private theorem mean12_178 : core data12 dataPacked12 178 = true :=
  numericU178 Numeric.ok_12_178_a4 Numeric.ok_12_178_a3 Numeric.ok_12_178_a2 Numeric.ok_12_178_b4 Numeric.ok_12_178_b3 Numeric.ok_12_178_b2
private theorem mean12_179 : core data12 dataPacked12 179 = true :=
  numericU179 Numeric.ok_12_179_a4 Numeric.ok_12_179_a3 Numeric.ok_12_179_a2 Numeric.ok_12_179_b4 Numeric.ok_12_179_b3 Numeric.ok_12_179_b2
private theorem mean12_180 : core data12 dataPacked12 180 = true :=
  numericU180 Numeric.ok_12_180_a4 Numeric.ok_12_180_a3 Numeric.ok_12_180_a2 Numeric.ok_12_180_b4 Numeric.ok_12_180_b3 Numeric.ok_12_180_b2
private theorem mean12_181 : core data12 dataPacked12 181 = true :=
  numericU181 Numeric.ok_12_181_a4 Numeric.ok_12_181_a3 Numeric.ok_12_181_a2 Numeric.ok_12_181_b4 Numeric.ok_12_181_b3 Numeric.ok_12_181_b2
private theorem mean12_182 : core data12 dataPacked12 182 = true :=
  numericU182 Numeric.ok_12_182_a4 Numeric.ok_12_182_a3 Numeric.ok_12_182_a2 Numeric.ok_12_182_b4 Numeric.ok_12_182_b3 Numeric.ok_12_182_b2
private theorem mean12_183 : core data12 dataPacked12 183 = true :=
  numericU183 Numeric.ok_12_183_a4 Numeric.ok_12_183_a3 Numeric.ok_12_183_a2 Numeric.ok_12_183_b4 Numeric.ok_12_183_b3 Numeric.ok_12_183_b2

theorem spanE12V176 : Segment data12 dataPacked12 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean12_176)
  (single mean12_177))
  (join 178 1 1
  (single mean12_178)
  (single mean12_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean12_180)
  (single mean12_181))
  (join 182 1 1
  (single mean12_182)
  (single mean12_183))))

private theorem mean12_184 : core data12 dataPacked12 184 = true :=
  numericU184 Numeric.ok_12_184_a4 Numeric.ok_12_184_a3 Numeric.ok_12_184_a2 Numeric.ok_12_184_b4 Numeric.ok_12_184_b3 Numeric.ok_12_184_b2
private theorem mean12_185 : core data12 dataPacked12 185 = true :=
  numericU185 Numeric.ok_12_185_a4 Numeric.ok_12_185_a3 Numeric.ok_12_185_a2 Numeric.ok_12_185_b4 Numeric.ok_12_185_b3 Numeric.ok_12_185_b2
private theorem mean12_186 : core data12 dataPacked12 186 = true :=
  numericU186 Numeric.ok_12_186_a4 Numeric.ok_12_186_a3 Numeric.ok_12_186_a2 Numeric.ok_12_186_b4 Numeric.ok_12_186_b3 Numeric.ok_12_186_b2
private theorem mean12_187 : core data12 dataPacked12 187 = true :=
  numericU187 Numeric.ok_12_187_a4 Numeric.ok_12_187_a3 Numeric.ok_12_187_a2 Numeric.ok_12_187_b4 Numeric.ok_12_187_b3 Numeric.ok_12_187_b2
private theorem mean12_188 : core data12 dataPacked12 188 = true :=
  numericU188 Numeric.ok_12_188_a4 Numeric.ok_12_188_a3 Numeric.ok_12_188_a2 Numeric.ok_12_188_b4 Numeric.ok_12_188_b3 Numeric.ok_12_188_b2
private theorem mean12_189 : core data12 dataPacked12 189 = true :=
  numericU189 Numeric.ok_12_189_a4 Numeric.ok_12_189_a3 Numeric.ok_12_189_a2 Numeric.ok_12_189_b4 Numeric.ok_12_189_b3 Numeric.ok_12_189_b2
private theorem mean12_190 : core data12 dataPacked12 190 = true :=
  numericU190 Numeric.ok_12_190_a4 Numeric.ok_12_190_a3 Numeric.ok_12_190_a2 Numeric.ok_12_190_b4 Numeric.ok_12_190_b3 Numeric.ok_12_190_b2
private theorem mean12_191 : core data12 dataPacked12 191 = true :=
  numericU191 Numeric.ok_12_191_a4 Numeric.ok_12_191_a3 Numeric.ok_12_191_a2 Numeric.ok_12_191_b4 Numeric.ok_12_191_b3 Numeric.ok_12_191_b2

theorem spanE12V184 : Segment data12 dataPacked12 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean12_184)
  (single mean12_185))
  (join 186 1 1
  (single mean12_186)
  (single mean12_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean12_188)
  (single mean12_189))
  (join 190 1 1
  (single mean12_190)
  (single mean12_191))))

private theorem mean12_192 : core data12 dataPacked12 192 = true :=
  numericU192 Numeric.ok_12_192_a4 Numeric.ok_12_192_a3 Numeric.ok_12_192_a2 Numeric.ok_12_192_b4 Numeric.ok_12_192_b3 Numeric.ok_12_192_b2
private theorem mean12_193 : core data12 dataPacked12 193 = true :=
  numericU193 Numeric.ok_12_193_a4 Numeric.ok_12_193_a3 Numeric.ok_12_193_a2 Numeric.ok_12_193_b4 Numeric.ok_12_193_b3 Numeric.ok_12_193_b2
private theorem mean12_194 : core data12 dataPacked12 194 = true :=
  numericU194 Numeric.ok_12_194_a4 Numeric.ok_12_194_a3 Numeric.ok_12_194_a2 Numeric.ok_12_194_b4 Numeric.ok_12_194_b3 Numeric.ok_12_194_b2
private theorem mean12_195 : core data12 dataPacked12 195 = true :=
  numericU195 Numeric.ok_12_195_a4 Numeric.ok_12_195_a3 Numeric.ok_12_195_a2 Numeric.ok_12_195_b4 Numeric.ok_12_195_b3 Numeric.ok_12_195_b2
private theorem mean12_196 : core data12 dataPacked12 196 = true :=
  numericU196 Numeric.ok_12_196_a4 Numeric.ok_12_196_a3 Numeric.ok_12_196_a2 Numeric.ok_12_196_b4 Numeric.ok_12_196_b3 Numeric.ok_12_196_b2
private theorem mean12_197 : core data12 dataPacked12 197 = true :=
  numericU197 Numeric.ok_12_197_a4 Numeric.ok_12_197_a3 Numeric.ok_12_197_a2 Numeric.ok_12_197_b4 Numeric.ok_12_197_b3 Numeric.ok_12_197_b2
private theorem mean12_198 : core data12 dataPacked12 198 = true :=
  numericU198 Numeric.ok_12_198_a4 Numeric.ok_12_198_a3 Numeric.ok_12_198_a2 Numeric.ok_12_198_b4 Numeric.ok_12_198_b3 Numeric.ok_12_198_b2
private theorem mean12_199 : core data12 dataPacked12 199 = true :=
  numericU199 Numeric.ok_12_199_a4 Numeric.ok_12_199_a3 Numeric.ok_12_199_a2 Numeric.ok_12_199_b4 Numeric.ok_12_199_b3 Numeric.ok_12_199_b2

theorem spanE12V192 : Segment data12 dataPacked12 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean12_192)
  (single mean12_193))
  (join 194 1 1
  (single mean12_194)
  (single mean12_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean12_196)
  (single mean12_197))
  (join 198 1 1
  (single mean12_198)
  (single mean12_199))))

private theorem mean12_200 : core data12 dataPacked12 200 = true :=
  numericU200 Numeric.ok_12_200_a4 Numeric.ok_12_200_a3 Numeric.ok_12_200_b4 Numeric.ok_12_200_b3
private theorem mean12_201 : core data12 dataPacked12 201 = true :=
  numericU201 Numeric.ok_12_201_a4 Numeric.ok_12_201_a3 Numeric.ok_12_201_b4 Numeric.ok_12_201_b3
private theorem mean12_202 : core data12 dataPacked12 202 = true :=
  numericU202 Numeric.ok_12_202_a4 Numeric.ok_12_202_a3 Numeric.ok_12_202_b4 Numeric.ok_12_202_b3
private theorem mean12_203 : core data12 dataPacked12 203 = true :=
  numericU203 Numeric.ok_12_203_a4 Numeric.ok_12_203_a3 Numeric.ok_12_203_b4 Numeric.ok_12_203_b3
private theorem mean12_204 : core data12 dataPacked12 204 = true :=
  numericU204 Numeric.ok_12_204_a4 Numeric.ok_12_204_a3 Numeric.ok_12_204_b4 Numeric.ok_12_204_b3
private theorem mean12_205 : core data12 dataPacked12 205 = true :=
  numericU205 Numeric.ok_12_205_a4 Numeric.ok_12_205_a3 Numeric.ok_12_205_b4 Numeric.ok_12_205_b3
private theorem mean12_206 : core data12 dataPacked12 206 = true :=
  numericU206 Numeric.ok_12_206_a4 Numeric.ok_12_206_a3 Numeric.ok_12_206_b4 Numeric.ok_12_206_b3
private theorem mean12_207 : core data12 dataPacked12 207 = true :=
  numericU207 Numeric.ok_12_207_a4 Numeric.ok_12_207_a3 Numeric.ok_12_207_b4 Numeric.ok_12_207_b3

theorem spanE12V200 : Segment data12 dataPacked12 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean12_200)
  (single mean12_201))
  (join 202 1 1
  (single mean12_202)
  (single mean12_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean12_204)
  (single mean12_205))
  (join 206 1 1
  (single mean12_206)
  (single mean12_207))))

private theorem mean12_208 : core data12 dataPacked12 208 = true :=
  numericU208 Numeric.ok_12_208_a4 Numeric.ok_12_208_a3 Numeric.ok_12_208_b4 Numeric.ok_12_208_b3
private theorem mean12_209 : core data12 dataPacked12 209 = true :=
  numericU209 Numeric.ok_12_209_a4 Numeric.ok_12_209_a3 Numeric.ok_12_209_b4 Numeric.ok_12_209_b3
private theorem mean12_210 : core data12 dataPacked12 210 = true :=
  numericU210 Numeric.ok_12_210_a4 Numeric.ok_12_210_a3 Numeric.ok_12_210_b4 Numeric.ok_12_210_b3
private theorem mean12_211 : core data12 dataPacked12 211 = true :=
  numericU211 Numeric.ok_12_211_a4 Numeric.ok_12_211_a3 Numeric.ok_12_211_b4 Numeric.ok_12_211_b3
private theorem mean12_212 : core data12 dataPacked12 212 = true :=
  numericU212 Numeric.ok_12_212_a4 Numeric.ok_12_212_a3 Numeric.ok_12_212_b4 Numeric.ok_12_212_b3
private theorem mean12_213 : core data12 dataPacked12 213 = true :=
  numericU213 Numeric.ok_12_213_a4 Numeric.ok_12_213_a3 Numeric.ok_12_213_b4 Numeric.ok_12_213_b3
private theorem mean12_214 : core data12 dataPacked12 214 = true :=
  numericU214 Numeric.ok_12_214_a4 Numeric.ok_12_214_a3 Numeric.ok_12_214_b4 Numeric.ok_12_214_b3
private theorem mean12_215 : core data12 dataPacked12 215 = true :=
  numericU215 Numeric.ok_12_215_a4 Numeric.ok_12_215_a3 Numeric.ok_12_215_b4 Numeric.ok_12_215_b3

theorem spanE12V208 : Segment data12 dataPacked12 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean12_208)
  (single mean12_209))
  (join 210 1 1
  (single mean12_210)
  (single mean12_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean12_212)
  (single mean12_213))
  (join 214 1 1
  (single mean12_214)
  (single mean12_215))))

private theorem mean12_216 : core data12 dataPacked12 216 = true :=
  numericU216 Numeric.ok_12_216_a4 Numeric.ok_12_216_a3 Numeric.ok_12_216_b4 Numeric.ok_12_216_b3
private theorem mean12_217 : core data12 dataPacked12 217 = true :=
  numericU217 Numeric.ok_12_217_a4 Numeric.ok_12_217_a3 Numeric.ok_12_217_b4 Numeric.ok_12_217_b3
private theorem mean12_218 : core data12 dataPacked12 218 = true :=
  numericU218 Numeric.ok_12_218_a4 Numeric.ok_12_218_a3 Numeric.ok_12_218_b4 Numeric.ok_12_218_b3
private theorem mean12_219 : core data12 dataPacked12 219 = true :=
  numericU219 Numeric.ok_12_219_a4 Numeric.ok_12_219_a3 Numeric.ok_12_219_b4 Numeric.ok_12_219_b3
private theorem mean12_220 : core data12 dataPacked12 220 = true :=
  numericU220 Numeric.ok_12_220_a4 Numeric.ok_12_220_a3 Numeric.ok_12_220_b4 Numeric.ok_12_220_b3
private theorem mean12_221 : core data12 dataPacked12 221 = true :=
  numericU221 Numeric.ok_12_221_a4 Numeric.ok_12_221_a3 Numeric.ok_12_221_b4 Numeric.ok_12_221_b3
private theorem mean12_222 : core data12 dataPacked12 222 = true :=
  numericU222 Numeric.ok_12_222_a4 Numeric.ok_12_222_a3 Numeric.ok_12_222_b4 Numeric.ok_12_222_b3
private theorem mean12_223 : core data12 dataPacked12 223 = true :=
  numericU223 Numeric.ok_12_223_a4 Numeric.ok_12_223_a3 Numeric.ok_12_223_b4 Numeric.ok_12_223_b3

theorem spanE12V216 : Segment data12 dataPacked12 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean12_216)
  (single mean12_217))
  (join 218 1 1
  (single mean12_218)
  (single mean12_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean12_220)
  (single mean12_221))
  (join 222 1 1
  (single mean12_222)
  (single mean12_223))))

private theorem mean12_224 : core data12 dataPacked12 224 = true :=
  numericU224 Numeric.ok_12_224_a4 Numeric.ok_12_224_a3 Numeric.ok_12_224_b4 Numeric.ok_12_224_b3
private theorem mean12_225 : core data12 dataPacked12 225 = true :=
  numericU225 Numeric.ok_12_225_a4 Numeric.ok_12_225_a3 Numeric.ok_12_225_b4 Numeric.ok_12_225_b3
private theorem mean12_226 : core data12 dataPacked12 226 = true :=
  numericU226 Numeric.ok_12_226_a4 Numeric.ok_12_226_a3 Numeric.ok_12_226_b4 Numeric.ok_12_226_b3
private theorem mean12_227 : core data12 dataPacked12 227 = true :=
  numericU227 Numeric.ok_12_227_a4 Numeric.ok_12_227_a3 Numeric.ok_12_227_b4 Numeric.ok_12_227_b3
private theorem mean12_228 : core data12 dataPacked12 228 = true :=
  numericU228 Numeric.ok_12_228_a4 Numeric.ok_12_228_a3 Numeric.ok_12_228_b4 Numeric.ok_12_228_b3
private theorem mean12_229 : core data12 dataPacked12 229 = true :=
  numericU229 Numeric.ok_12_229_a4 Numeric.ok_12_229_a3 Numeric.ok_12_229_b4 Numeric.ok_12_229_b3
private theorem mean12_230 : core data12 dataPacked12 230 = true :=
  numericU230 Numeric.ok_12_230_a4 Numeric.ok_12_230_a3 Numeric.ok_12_230_b4 Numeric.ok_12_230_b3
private theorem mean12_231 : core data12 dataPacked12 231 = true :=
  numericU231 Numeric.ok_12_231_a4 Numeric.ok_12_231_a3 Numeric.ok_12_231_b4 Numeric.ok_12_231_b3

theorem spanE12V224 : Segment data12 dataPacked12 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean12_224)
  (single mean12_225))
  (join 226 1 1
  (single mean12_226)
  (single mean12_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean12_228)
  (single mean12_229))
  (join 230 1 1
  (single mean12_230)
  (single mean12_231))))

private theorem mean12_232 : core data12 dataPacked12 232 = true :=
  numericU232 Numeric.ok_12_232_a4 Numeric.ok_12_232_a3 Numeric.ok_12_232_b4 Numeric.ok_12_232_b3
private theorem mean12_233 : core data12 dataPacked12 233 = true :=
  numericU233 Numeric.ok_12_233_a4 Numeric.ok_12_233_a3 Numeric.ok_12_233_b4 Numeric.ok_12_233_b3
private theorem mean12_234 : core data12 dataPacked12 234 = true :=
  numericU234 Numeric.ok_12_234_a4 Numeric.ok_12_234_a3 Numeric.ok_12_234_b4 Numeric.ok_12_234_b3
private theorem mean12_235 : core data12 dataPacked12 235 = true :=
  numericU235 Numeric.ok_12_235_a4 Numeric.ok_12_235_a3 Numeric.ok_12_235_b4 Numeric.ok_12_235_b3
private theorem mean12_236 : core data12 dataPacked12 236 = true :=
  numericU236 Numeric.ok_12_236_a4 Numeric.ok_12_236_a3 Numeric.ok_12_236_b4 Numeric.ok_12_236_b3
private theorem mean12_237 : core data12 dataPacked12 237 = true :=
  numericU237 Numeric.ok_12_237_a4 Numeric.ok_12_237_a3 Numeric.ok_12_237_b4 Numeric.ok_12_237_b3
private theorem mean12_238 : core data12 dataPacked12 238 = true :=
  numericU238 Numeric.ok_12_238_a4 Numeric.ok_12_238_a3 Numeric.ok_12_238_b4 Numeric.ok_12_238_b3
private theorem mean12_239 : core data12 dataPacked12 239 = true :=
  numericU239 Numeric.ok_12_239_a4 Numeric.ok_12_239_a3 Numeric.ok_12_239_b4 Numeric.ok_12_239_b3

theorem spanE12V232 : Segment data12 dataPacked12 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean12_232)
  (single mean12_233))
  (join 234 1 1
  (single mean12_234)
  (single mean12_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean12_236)
  (single mean12_237))
  (join 238 1 1
  (single mean12_238)
  (single mean12_239))))

private theorem mean12_240 : core data12 dataPacked12 240 = true :=
  numericU240 Numeric.ok_12_240_a4 Numeric.ok_12_240_a3 Numeric.ok_12_240_b4 Numeric.ok_12_240_b3
private theorem mean12_241 : core data12 dataPacked12 241 = true :=
  numericU241 Numeric.ok_12_241_a4 Numeric.ok_12_241_a3 Numeric.ok_12_241_b4 Numeric.ok_12_241_b3
private theorem mean12_242 : core data12 dataPacked12 242 = true :=
  numericU242 Numeric.ok_12_242_a4 Numeric.ok_12_242_a3 Numeric.ok_12_242_b4 Numeric.ok_12_242_b3
private theorem mean12_243 : core data12 dataPacked12 243 = true :=
  numericU243 Numeric.ok_12_243_a4 Numeric.ok_12_243_a3 Numeric.ok_12_243_b4 Numeric.ok_12_243_b3
private theorem mean12_244 : core data12 dataPacked12 244 = true :=
  numericU244 Numeric.ok_12_244_a4 Numeric.ok_12_244_a3 Numeric.ok_12_244_b4 Numeric.ok_12_244_b3
private theorem mean12_245 : core data12 dataPacked12 245 = true :=
  numericU245 Numeric.ok_12_245_a4 Numeric.ok_12_245_a3 Numeric.ok_12_245_b4 Numeric.ok_12_245_b3
private theorem mean12_246 : core data12 dataPacked12 246 = true :=
  numericU246 Numeric.ok_12_246_a4 Numeric.ok_12_246_a3 Numeric.ok_12_246_b4 Numeric.ok_12_246_b3
private theorem mean12_247 : core data12 dataPacked12 247 = true :=
  numericU247 Numeric.ok_12_247_a4 Numeric.ok_12_247_a3 Numeric.ok_12_247_b4 Numeric.ok_12_247_b3

theorem spanE12V240 : Segment data12 dataPacked12 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean12_240)
  (single mean12_241))
  (join 242 1 1
  (single mean12_242)
  (single mean12_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean12_244)
  (single mean12_245))
  (join 246 1 1
  (single mean12_246)
  (single mean12_247))))

private theorem mean12_248 : core data12 dataPacked12 248 = true :=
  numericU248 Numeric.ok_12_248_a4 Numeric.ok_12_248_a3 Numeric.ok_12_248_b4 Numeric.ok_12_248_b3
private theorem mean12_249 : core data12 dataPacked12 249 = true :=
  numericU249 Numeric.ok_12_249_a4 Numeric.ok_12_249_a3 Numeric.ok_12_249_b4 Numeric.ok_12_249_b3
private theorem mean12_250 : core data12 dataPacked12 250 = true :=
  numericU250 Numeric.ok_12_250_a4 Numeric.ok_12_250_a3 Numeric.ok_12_250_b4 Numeric.ok_12_250_b3
private theorem mean12_251 : core data12 dataPacked12 251 = true :=
  numericU251 Numeric.ok_12_251_a4 Numeric.ok_12_251_a3 Numeric.ok_12_251_b4 Numeric.ok_12_251_b3
private theorem mean12_252 : core data12 dataPacked12 252 = true :=
  numericU252 Numeric.ok_12_252_a4 Numeric.ok_12_252_a3 Numeric.ok_12_252_b4 Numeric.ok_12_252_b3
private theorem mean12_253 : core data12 dataPacked12 253 = true :=
  numericU253 Numeric.ok_12_253_a4 Numeric.ok_12_253_a3 Numeric.ok_12_253_b4 Numeric.ok_12_253_b3
private theorem mean12_254 : core data12 dataPacked12 254 = true :=
  numericU254 Numeric.ok_12_254_a4 Numeric.ok_12_254_a3 Numeric.ok_12_254_b4 Numeric.ok_12_254_b3
private theorem mean12_255 : core data12 dataPacked12 255 = true :=
  numericU255 Numeric.ok_12_255_a4 Numeric.ok_12_255_a3 Numeric.ok_12_255_b4 Numeric.ok_12_255_b3

theorem spanE12V248 : Segment data12 dataPacked12 248 8 :=
  (join 248 4 4
  (join 248 2 2
  (join 248 1 1
  (single mean12_248)
  (single mean12_249))
  (join 250 1 1
  (single mean12_250)
  (single mean12_251)))
  (join 252 2 2
  (join 252 1 1
  (single mean12_252)
  (single mean12_253))
  (join 254 1 1
  (single mean12_254)
  (single mean12_255))))

private theorem mean12_256 : core data12 dataPacked12 256 = true :=
  numericU256 Numeric.ok_12_256_a4 Numeric.ok_12_256_a3 Numeric.ok_12_256_b4 Numeric.ok_12_256_b3
private theorem mean12_257 : core data12 dataPacked12 257 = true :=
  numericU257 Numeric.ok_12_257_a4 Numeric.ok_12_257_a3 Numeric.ok_12_257_b4 Numeric.ok_12_257_b3
private theorem mean12_258 : core data12 dataPacked12 258 = true :=
  numericU258 Numeric.ok_12_258_a4 Numeric.ok_12_258_a3 Numeric.ok_12_258_b4 Numeric.ok_12_258_b3
private theorem mean12_259 : core data12 dataPacked12 259 = true :=
  numericU259 Numeric.ok_12_259_a4 Numeric.ok_12_259_a3 Numeric.ok_12_259_b4 Numeric.ok_12_259_b3
private theorem mean12_260 : core data12 dataPacked12 260 = true :=
  numericU260 Numeric.ok_12_260_a4 Numeric.ok_12_260_a3 Numeric.ok_12_260_b4 Numeric.ok_12_260_b3
private theorem mean12_261 : core data12 dataPacked12 261 = true :=
  numericU261 Numeric.ok_12_261_a4 Numeric.ok_12_261_a3 Numeric.ok_12_261_b4 Numeric.ok_12_261_b3
private theorem mean12_262 : core data12 dataPacked12 262 = true :=
  numericU262 Numeric.ok_12_262_a4 Numeric.ok_12_262_a3 Numeric.ok_12_262_b4 Numeric.ok_12_262_b3
private theorem mean12_263 : core data12 dataPacked12 263 = true :=
  numericU263 Numeric.ok_12_263_a4 Numeric.ok_12_263_a3 Numeric.ok_12_263_b4 Numeric.ok_12_263_b3

theorem spanE12V256 : Segment data12 dataPacked12 256 8 :=
  (join 256 4 4
  (join 256 2 2
  (join 256 1 1
  (single mean12_256)
  (single mean12_257))
  (join 258 1 1
  (single mean12_258)
  (single mean12_259)))
  (join 260 2 2
  (join 260 1 1
  (single mean12_260)
  (single mean12_261))
  (join 262 1 1
  (single mean12_262)
  (single mean12_263))))

private theorem mean12_264 : core data12 dataPacked12 264 = true :=
  numericU264 Numeric.ok_12_264_a4 Numeric.ok_12_264_a3 Numeric.ok_12_264_b4 Numeric.ok_12_264_b3
private theorem mean12_265 : core data12 dataPacked12 265 = true :=
  numericU265 Numeric.ok_12_265_a4 Numeric.ok_12_265_a3 Numeric.ok_12_265_b4 Numeric.ok_12_265_b3
private theorem mean12_266 : core data12 dataPacked12 266 = true :=
  numericU266 Numeric.ok_12_266_a4 Numeric.ok_12_266_a3 Numeric.ok_12_266_b4 Numeric.ok_12_266_b3
private theorem mean12_267 : core data12 dataPacked12 267 = true :=
  numericU267 Numeric.ok_12_267_a4 Numeric.ok_12_267_a3 Numeric.ok_12_267_b4 Numeric.ok_12_267_b3
private theorem mean12_268 : core data12 dataPacked12 268 = true :=
  numericU268 Numeric.ok_12_268_a4 Numeric.ok_12_268_a3 Numeric.ok_12_268_b4 Numeric.ok_12_268_b3
private theorem mean12_269 : core data12 dataPacked12 269 = true :=
  numericU269 Numeric.ok_12_269_a4 Numeric.ok_12_269_a3 Numeric.ok_12_269_b4 Numeric.ok_12_269_b3
private theorem mean12_270 : core data12 dataPacked12 270 = true :=
  numericU270 Numeric.ok_12_270_a4 Numeric.ok_12_270_a3 Numeric.ok_12_270_b4 Numeric.ok_12_270_b3
private theorem mean12_271 : core data12 dataPacked12 271 = true :=
  numericU271 Numeric.ok_12_271_a4 Numeric.ok_12_271_a3 Numeric.ok_12_271_b4 Numeric.ok_12_271_b3

theorem spanE12V264 : Segment data12 dataPacked12 264 8 :=
  (join 264 4 4
  (join 264 2 2
  (join 264 1 1
  (single mean12_264)
  (single mean12_265))
  (join 266 1 1
  (single mean12_266)
  (single mean12_267)))
  (join 268 2 2
  (join 268 1 1
  (single mean12_268)
  (single mean12_269))
  (join 270 1 1
  (single mean12_270)
  (single mean12_271))))

private theorem mean12_272 : core data12 dataPacked12 272 = true :=
  numericU272 Numeric.ok_12_272_a4 Numeric.ok_12_272_a3 Numeric.ok_12_272_b4 Numeric.ok_12_272_b3
private theorem mean12_273 : core data12 dataPacked12 273 = true :=
  numericU273 Numeric.ok_12_273_a4 Numeric.ok_12_273_a3 Numeric.ok_12_273_b4 Numeric.ok_12_273_b3
private theorem mean12_274 : core data12 dataPacked12 274 = true :=
  numericU274 Numeric.ok_12_274_a4 Numeric.ok_12_274_a3 Numeric.ok_12_274_b4 Numeric.ok_12_274_b3
private theorem mean12_275 : core data12 dataPacked12 275 = true :=
  numericU275 Numeric.ok_12_275_a4 Numeric.ok_12_275_a3 Numeric.ok_12_275_b4 Numeric.ok_12_275_b3
private theorem mean12_276 : core data12 dataPacked12 276 = true :=
  numericU276 Numeric.ok_12_276_a4 Numeric.ok_12_276_a3 Numeric.ok_12_276_b4 Numeric.ok_12_276_b3
private theorem mean12_277 : core data12 dataPacked12 277 = true :=
  numericU277 Numeric.ok_12_277_a4 Numeric.ok_12_277_a3 Numeric.ok_12_277_b4 Numeric.ok_12_277_b3
private theorem mean12_278 : core data12 dataPacked12 278 = true :=
  numericU278 Numeric.ok_12_278_a4 Numeric.ok_12_278_a3 Numeric.ok_12_278_b4 Numeric.ok_12_278_b3
private theorem mean12_279 : core data12 dataPacked12 279 = true :=
  numericU279 Numeric.ok_12_279_a4 Numeric.ok_12_279_a3 Numeric.ok_12_279_b4 Numeric.ok_12_279_b3

theorem spanE12V272 : Segment data12 dataPacked12 272 8 :=
  (join 272 4 4
  (join 272 2 2
  (join 272 1 1
  (single mean12_272)
  (single mean12_273))
  (join 274 1 1
  (single mean12_274)
  (single mean12_275)))
  (join 276 2 2
  (join 276 1 1
  (single mean12_276)
  (single mean12_277))
  (join 278 1 1
  (single mean12_278)
  (single mean12_279))))

private theorem mean12_280 : core data12 dataPacked12 280 = true :=
  numericU280 Numeric.ok_12_280_a4 Numeric.ok_12_280_a3 Numeric.ok_12_280_b4 Numeric.ok_12_280_b3
private theorem mean12_281 : core data12 dataPacked12 281 = true :=
  numericU281 Numeric.ok_12_281_a4 Numeric.ok_12_281_a3 Numeric.ok_12_281_b4 Numeric.ok_12_281_b3
private theorem mean12_282 : core data12 dataPacked12 282 = true :=
  numericU282 Numeric.ok_12_282_a4 Numeric.ok_12_282_a3 Numeric.ok_12_282_b4 Numeric.ok_12_282_b3
private theorem mean12_283 : core data12 dataPacked12 283 = true :=
  numericU283 Numeric.ok_12_283_a4 Numeric.ok_12_283_a3 Numeric.ok_12_283_b4 Numeric.ok_12_283_b3
private theorem mean12_284 : core data12 dataPacked12 284 = true :=
  numericU284 Numeric.ok_12_284_a4 Numeric.ok_12_284_a3 Numeric.ok_12_284_b4 Numeric.ok_12_284_b3
private theorem mean12_285 : core data12 dataPacked12 285 = true :=
  numericU285 Numeric.ok_12_285_a4 Numeric.ok_12_285_a3 Numeric.ok_12_285_b4 Numeric.ok_12_285_b3
private theorem mean12_286 : core data12 dataPacked12 286 = true :=
  numericU286 Numeric.ok_12_286_a4 Numeric.ok_12_286_a3 Numeric.ok_12_286_b4 Numeric.ok_12_286_b3
private theorem mean12_287 : core data12 dataPacked12 287 = true :=
  numericU287 Numeric.ok_12_287_a4 Numeric.ok_12_287_a3 Numeric.ok_12_287_b4 Numeric.ok_12_287_b3

theorem spanE12V280 : Segment data12 dataPacked12 280 8 :=
  (join 280 4 4
  (join 280 2 2
  (join 280 1 1
  (single mean12_280)
  (single mean12_281))
  (join 282 1 1
  (single mean12_282)
  (single mean12_283)))
  (join 284 2 2
  (join 284 1 1
  (single mean12_284)
  (single mean12_285))
  (join 286 1 1
  (single mean12_286)
  (single mean12_287))))

private theorem mean12_288 : core data12 dataPacked12 288 = true :=
  numericU288 Numeric.ok_12_288_a4 Numeric.ok_12_288_a3 Numeric.ok_12_288_b4 Numeric.ok_12_288_b3
private theorem mean12_289 : core data12 dataPacked12 289 = true :=
  numericU289 Numeric.ok_12_289_a4 Numeric.ok_12_289_a3 Numeric.ok_12_289_b4 Numeric.ok_12_289_b3
private theorem mean12_290 : core data12 dataPacked12 290 = true :=
  numericU290 Numeric.ok_12_290_a4 Numeric.ok_12_290_a3 Numeric.ok_12_290_b4 Numeric.ok_12_290_b3
private theorem mean12_291 : core data12 dataPacked12 291 = true :=
  numericU291 Numeric.ok_12_291_a4 Numeric.ok_12_291_a3 Numeric.ok_12_291_b4 Numeric.ok_12_291_b3
private theorem mean12_292 : core data12 dataPacked12 292 = true :=
  numericU292 Numeric.ok_12_292_a4 Numeric.ok_12_292_a3 Numeric.ok_12_292_b4 Numeric.ok_12_292_b3
private theorem mean12_293 : core data12 dataPacked12 293 = true :=
  numericU293 Numeric.ok_12_293_a4 Numeric.ok_12_293_a3 Numeric.ok_12_293_b4 Numeric.ok_12_293_b3
private theorem mean12_294 : core data12 dataPacked12 294 = true :=
  numericU294 Numeric.ok_12_294_a4 Numeric.ok_12_294_a3 Numeric.ok_12_294_b4 Numeric.ok_12_294_b3
private theorem mean12_295 : core data12 dataPacked12 295 = true :=
  numericU295 Numeric.ok_12_295_a4 Numeric.ok_12_295_a3 Numeric.ok_12_295_b4 Numeric.ok_12_295_b3

theorem spanE12V288 : Segment data12 dataPacked12 288 8 :=
  (join 288 4 4
  (join 288 2 2
  (join 288 1 1
  (single mean12_288)
  (single mean12_289))
  (join 290 1 1
  (single mean12_290)
  (single mean12_291)))
  (join 292 2 2
  (join 292 1 1
  (single mean12_292)
  (single mean12_293))
  (join 294 1 1
  (single mean12_294)
  (single mean12_295))))

private theorem mean12_296 : core data12 dataPacked12 296 = true :=
  numericU296 Numeric.ok_12_296_a4 Numeric.ok_12_296_a3 Numeric.ok_12_296_b4 Numeric.ok_12_296_b3
private theorem mean12_297 : core data12 dataPacked12 297 = true :=
  numericU297 Numeric.ok_12_297_a4 Numeric.ok_12_297_a3 Numeric.ok_12_297_b4 Numeric.ok_12_297_b3
private theorem mean12_298 : core data12 dataPacked12 298 = true :=
  numericU298 Numeric.ok_12_298_a4 Numeric.ok_12_298_a3 Numeric.ok_12_298_b4 Numeric.ok_12_298_b3
private theorem mean12_299 : core data12 dataPacked12 299 = true :=
  numericU299 Numeric.ok_12_299_a4 Numeric.ok_12_299_a3 Numeric.ok_12_299_b4 Numeric.ok_12_299_b3
private theorem mean12_300 : core data12 dataPacked12 300 = true :=
  numericU300 Numeric.ok_12_300_a4 Numeric.ok_12_300_b4

theorem spanE12V296 : Segment data12 dataPacked12 296 5 :=
  (join 296 2 3
  (join 296 1 1
  (single mean12_296)
  (single mean12_297))
  (join 298 1 2
  (single mean12_298)
  (join 299 1 1
  (single mean12_299)
  (single mean12_300))))


end Reservations.Exterior.CertKernel.Ultra
