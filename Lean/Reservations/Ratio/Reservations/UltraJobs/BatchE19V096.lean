import Reservations.UltraData19
import Reservations.TestU080
import Reservations.TestU160
import Reservations.TestU240
import Reservations.Numeric.E19V096
import Reservations.Numeric.E19V112
import Reservations.Numeric.E19V128
import Reservations.Numeric.E19V136
import Reservations.Numeric.E19V144
import Reservations.Numeric.E19V152
import Reservations.Numeric.E19V160
import Reservations.Numeric.E19V168
import Reservations.Numeric.E19V176
import Reservations.Numeric.E19V184
import Reservations.Numeric.E19V192
import Reservations.Numeric.E19V200
import Reservations.Numeric.E19V208
import Reservations.Numeric.E19V216
import Reservations.Numeric.E19V224
import Reservations.Numeric.E19V232
import Reservations.Numeric.E19V240

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean19_096 : core data19 dataPacked19 96 = true :=
  numericU096 Numeric.ok_19_096_a4 Numeric.ok_19_096_a3 Numeric.ok_19_096_a2 Numeric.ok_19_096_a1
private theorem mean19_097 : core data19 dataPacked19 97 = true :=
  numericU097 Numeric.ok_19_097_a4 Numeric.ok_19_097_a3 Numeric.ok_19_097_a2 Numeric.ok_19_097_a1
private theorem mean19_098 : core data19 dataPacked19 98 = true :=
  numericU098 Numeric.ok_19_098_a4 Numeric.ok_19_098_a3 Numeric.ok_19_098_a2 Numeric.ok_19_098_a1
private theorem mean19_099 : core data19 dataPacked19 99 = true :=
  numericU099 Numeric.ok_19_099_a4 Numeric.ok_19_099_a3 Numeric.ok_19_099_a2 Numeric.ok_19_099_a1
private theorem mean19_100 : core data19 dataPacked19 100 = true :=
  numericU100 Numeric.ok_19_100_a4 Numeric.ok_19_100_a3 Numeric.ok_19_100_a2 Numeric.ok_19_100_b4 Numeric.ok_19_100_b3 Numeric.ok_19_100_b2
private theorem mean19_101 : core data19 dataPacked19 101 = true :=
  numericU101 Numeric.ok_19_101_a4 Numeric.ok_19_101_a3 Numeric.ok_19_101_a2 Numeric.ok_19_101_b4 Numeric.ok_19_101_b3 Numeric.ok_19_101_b2
private theorem mean19_102 : core data19 dataPacked19 102 = true :=
  numericU102 Numeric.ok_19_102_a4 Numeric.ok_19_102_a3 Numeric.ok_19_102_a2 Numeric.ok_19_102_b4 Numeric.ok_19_102_b3 Numeric.ok_19_102_b2
private theorem mean19_103 : core data19 dataPacked19 103 = true :=
  numericU103 Numeric.ok_19_103_a4 Numeric.ok_19_103_a3 Numeric.ok_19_103_a2 Numeric.ok_19_103_b4 Numeric.ok_19_103_b3 Numeric.ok_19_103_b2

theorem spanE19V096 : Segment data19 dataPacked19 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean19_096)
  (single mean19_097))
  (join 98 1 1
  (single mean19_098)
  (single mean19_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean19_100)
  (single mean19_101))
  (join 102 1 1
  (single mean19_102)
  (single mean19_103))))

private theorem mean19_112 : core data19 dataPacked19 112 = true :=
  numericU112 Numeric.ok_19_112_a4 Numeric.ok_19_112_a3 Numeric.ok_19_112_a2 Numeric.ok_19_112_b4 Numeric.ok_19_112_b3 Numeric.ok_19_112_b2
private theorem mean19_113 : core data19 dataPacked19 113 = true :=
  numericU113 Numeric.ok_19_113_a4 Numeric.ok_19_113_a3 Numeric.ok_19_113_a2 Numeric.ok_19_113_b4 Numeric.ok_19_113_b3 Numeric.ok_19_113_b2
private theorem mean19_114 : core data19 dataPacked19 114 = true :=
  numericU114 Numeric.ok_19_114_a4 Numeric.ok_19_114_a3 Numeric.ok_19_114_a2 Numeric.ok_19_114_b4 Numeric.ok_19_114_b3 Numeric.ok_19_114_b2
private theorem mean19_115 : core data19 dataPacked19 115 = true :=
  numericU115 Numeric.ok_19_115_a4 Numeric.ok_19_115_a3 Numeric.ok_19_115_a2 Numeric.ok_19_115_b4 Numeric.ok_19_115_b3 Numeric.ok_19_115_b2
private theorem mean19_116 : core data19 dataPacked19 116 = true :=
  numericU116 Numeric.ok_19_116_a4 Numeric.ok_19_116_a3 Numeric.ok_19_116_a2 Numeric.ok_19_116_b4 Numeric.ok_19_116_b3 Numeric.ok_19_116_b2
private theorem mean19_117 : core data19 dataPacked19 117 = true :=
  numericU117 Numeric.ok_19_117_a4 Numeric.ok_19_117_a3 Numeric.ok_19_117_a2 Numeric.ok_19_117_b4 Numeric.ok_19_117_b3 Numeric.ok_19_117_b2
private theorem mean19_118 : core data19 dataPacked19 118 = true :=
  numericU118 Numeric.ok_19_118_a4 Numeric.ok_19_118_a3 Numeric.ok_19_118_a2 Numeric.ok_19_118_b4 Numeric.ok_19_118_b3 Numeric.ok_19_118_b2
private theorem mean19_119 : core data19 dataPacked19 119 = true :=
  numericU119 Numeric.ok_19_119_a4 Numeric.ok_19_119_a3 Numeric.ok_19_119_a2 Numeric.ok_19_119_b4 Numeric.ok_19_119_b3 Numeric.ok_19_119_b2

theorem spanE19V112 : Segment data19 dataPacked19 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean19_112)
  (single mean19_113))
  (join 114 1 1
  (single mean19_114)
  (single mean19_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean19_116)
  (single mean19_117))
  (join 118 1 1
  (single mean19_118)
  (single mean19_119))))

private theorem mean19_128 : core data19 dataPacked19 128 = true :=
  numericU128 Numeric.ok_19_128_a4 Numeric.ok_19_128_a3 Numeric.ok_19_128_a2 Numeric.ok_19_128_b4 Numeric.ok_19_128_b3 Numeric.ok_19_128_b2
private theorem mean19_129 : core data19 dataPacked19 129 = true :=
  numericU129 Numeric.ok_19_129_a4 Numeric.ok_19_129_a3 Numeric.ok_19_129_a2 Numeric.ok_19_129_b4 Numeric.ok_19_129_b3 Numeric.ok_19_129_b2
private theorem mean19_130 : core data19 dataPacked19 130 = true :=
  numericU130 Numeric.ok_19_130_a4 Numeric.ok_19_130_a3 Numeric.ok_19_130_a2 Numeric.ok_19_130_b4 Numeric.ok_19_130_b3 Numeric.ok_19_130_b2
private theorem mean19_131 : core data19 dataPacked19 131 = true :=
  numericU131 Numeric.ok_19_131_a4 Numeric.ok_19_131_a3 Numeric.ok_19_131_a2 Numeric.ok_19_131_b4 Numeric.ok_19_131_b3 Numeric.ok_19_131_b2
private theorem mean19_132 : core data19 dataPacked19 132 = true :=
  numericU132 Numeric.ok_19_132_a4 Numeric.ok_19_132_a3 Numeric.ok_19_132_a2 Numeric.ok_19_132_b4 Numeric.ok_19_132_b3 Numeric.ok_19_132_b2
private theorem mean19_133 : core data19 dataPacked19 133 = true :=
  numericU133 Numeric.ok_19_133_a4 Numeric.ok_19_133_a3 Numeric.ok_19_133_a2 Numeric.ok_19_133_b4 Numeric.ok_19_133_b3 Numeric.ok_19_133_b2
private theorem mean19_134 : core data19 dataPacked19 134 = true :=
  numericU134 Numeric.ok_19_134_a4 Numeric.ok_19_134_a3 Numeric.ok_19_134_a2 Numeric.ok_19_134_b4 Numeric.ok_19_134_b3 Numeric.ok_19_134_b2
private theorem mean19_135 : core data19 dataPacked19 135 = true :=
  numericU135 Numeric.ok_19_135_a4 Numeric.ok_19_135_a3 Numeric.ok_19_135_a2 Numeric.ok_19_135_b4 Numeric.ok_19_135_b3 Numeric.ok_19_135_b2

theorem spanE19V128 : Segment data19 dataPacked19 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean19_128)
  (single mean19_129))
  (join 130 1 1
  (single mean19_130)
  (single mean19_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean19_132)
  (single mean19_133))
  (join 134 1 1
  (single mean19_134)
  (single mean19_135))))

private theorem mean19_136 : core data19 dataPacked19 136 = true :=
  numericU136 Numeric.ok_19_136_a4 Numeric.ok_19_136_a3 Numeric.ok_19_136_a2 Numeric.ok_19_136_b4 Numeric.ok_19_136_b3 Numeric.ok_19_136_b2
private theorem mean19_137 : core data19 dataPacked19 137 = true :=
  numericU137 Numeric.ok_19_137_a4 Numeric.ok_19_137_a3 Numeric.ok_19_137_a2 Numeric.ok_19_137_b4 Numeric.ok_19_137_b3 Numeric.ok_19_137_b2
private theorem mean19_138 : core data19 dataPacked19 138 = true :=
  numericU138 Numeric.ok_19_138_a4 Numeric.ok_19_138_a3 Numeric.ok_19_138_a2 Numeric.ok_19_138_b4 Numeric.ok_19_138_b3 Numeric.ok_19_138_b2
private theorem mean19_139 : core data19 dataPacked19 139 = true :=
  numericU139 Numeric.ok_19_139_a4 Numeric.ok_19_139_a3 Numeric.ok_19_139_a2 Numeric.ok_19_139_b4 Numeric.ok_19_139_b3 Numeric.ok_19_139_b2
private theorem mean19_140 : core data19 dataPacked19 140 = true :=
  numericU140 Numeric.ok_19_140_a4 Numeric.ok_19_140_a3 Numeric.ok_19_140_a2 Numeric.ok_19_140_b4 Numeric.ok_19_140_b3 Numeric.ok_19_140_b2
private theorem mean19_141 : core data19 dataPacked19 141 = true :=
  numericU141 Numeric.ok_19_141_a4 Numeric.ok_19_141_a3 Numeric.ok_19_141_a2 Numeric.ok_19_141_b4 Numeric.ok_19_141_b3 Numeric.ok_19_141_b2
private theorem mean19_142 : core data19 dataPacked19 142 = true :=
  numericU142 Numeric.ok_19_142_a4 Numeric.ok_19_142_a3 Numeric.ok_19_142_a2 Numeric.ok_19_142_b4 Numeric.ok_19_142_b3 Numeric.ok_19_142_b2
private theorem mean19_143 : core data19 dataPacked19 143 = true :=
  numericU143 Numeric.ok_19_143_a4 Numeric.ok_19_143_a3 Numeric.ok_19_143_a2 Numeric.ok_19_143_b4 Numeric.ok_19_143_b3 Numeric.ok_19_143_b2

theorem spanE19V136 : Segment data19 dataPacked19 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean19_136)
  (single mean19_137))
  (join 138 1 1
  (single mean19_138)
  (single mean19_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean19_140)
  (single mean19_141))
  (join 142 1 1
  (single mean19_142)
  (single mean19_143))))

private theorem mean19_144 : core data19 dataPacked19 144 = true :=
  numericU144 Numeric.ok_19_144_a4 Numeric.ok_19_144_a3 Numeric.ok_19_144_a2 Numeric.ok_19_144_b4 Numeric.ok_19_144_b3 Numeric.ok_19_144_b2
private theorem mean19_145 : core data19 dataPacked19 145 = true :=
  numericU145 Numeric.ok_19_145_a4 Numeric.ok_19_145_a3 Numeric.ok_19_145_a2 Numeric.ok_19_145_b4 Numeric.ok_19_145_b3 Numeric.ok_19_145_b2
private theorem mean19_146 : core data19 dataPacked19 146 = true :=
  numericU146 Numeric.ok_19_146_a4 Numeric.ok_19_146_a3 Numeric.ok_19_146_a2 Numeric.ok_19_146_b4 Numeric.ok_19_146_b3 Numeric.ok_19_146_b2
private theorem mean19_147 : core data19 dataPacked19 147 = true :=
  numericU147 Numeric.ok_19_147_a4 Numeric.ok_19_147_a3 Numeric.ok_19_147_a2 Numeric.ok_19_147_b4 Numeric.ok_19_147_b3 Numeric.ok_19_147_b2
private theorem mean19_148 : core data19 dataPacked19 148 = true :=
  numericU148 Numeric.ok_19_148_a4 Numeric.ok_19_148_a3 Numeric.ok_19_148_a2 Numeric.ok_19_148_b4 Numeric.ok_19_148_b3 Numeric.ok_19_148_b2
private theorem mean19_149 : core data19 dataPacked19 149 = true :=
  numericU149 Numeric.ok_19_149_a4 Numeric.ok_19_149_a3 Numeric.ok_19_149_a2 Numeric.ok_19_149_b4 Numeric.ok_19_149_b3 Numeric.ok_19_149_b2
private theorem mean19_150 : core data19 dataPacked19 150 = true :=
  numericU150 Numeric.ok_19_150_a4 Numeric.ok_19_150_a3 Numeric.ok_19_150_a2 Numeric.ok_19_150_b4 Numeric.ok_19_150_b3 Numeric.ok_19_150_b2
private theorem mean19_151 : core data19 dataPacked19 151 = true :=
  numericU151 Numeric.ok_19_151_a4 Numeric.ok_19_151_a3 Numeric.ok_19_151_a2 Numeric.ok_19_151_b4 Numeric.ok_19_151_b3 Numeric.ok_19_151_b2

theorem spanE19V144 : Segment data19 dataPacked19 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean19_144)
  (single mean19_145))
  (join 146 1 1
  (single mean19_146)
  (single mean19_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean19_148)
  (single mean19_149))
  (join 150 1 1
  (single mean19_150)
  (single mean19_151))))

private theorem mean19_152 : core data19 dataPacked19 152 = true :=
  numericU152 Numeric.ok_19_152_a4 Numeric.ok_19_152_a3 Numeric.ok_19_152_a2 Numeric.ok_19_152_b4 Numeric.ok_19_152_b3 Numeric.ok_19_152_b2
private theorem mean19_153 : core data19 dataPacked19 153 = true :=
  numericU153 Numeric.ok_19_153_a4 Numeric.ok_19_153_a3 Numeric.ok_19_153_a2 Numeric.ok_19_153_b4 Numeric.ok_19_153_b3 Numeric.ok_19_153_b2
private theorem mean19_154 : core data19 dataPacked19 154 = true :=
  numericU154 Numeric.ok_19_154_a4 Numeric.ok_19_154_a3 Numeric.ok_19_154_a2 Numeric.ok_19_154_b4 Numeric.ok_19_154_b3 Numeric.ok_19_154_b2
private theorem mean19_155 : core data19 dataPacked19 155 = true :=
  numericU155 Numeric.ok_19_155_a4 Numeric.ok_19_155_a3 Numeric.ok_19_155_a2 Numeric.ok_19_155_b4 Numeric.ok_19_155_b3 Numeric.ok_19_155_b2
private theorem mean19_156 : core data19 dataPacked19 156 = true :=
  numericU156 Numeric.ok_19_156_a4 Numeric.ok_19_156_a3 Numeric.ok_19_156_a2 Numeric.ok_19_156_b4 Numeric.ok_19_156_b3 Numeric.ok_19_156_b2
private theorem mean19_157 : core data19 dataPacked19 157 = true :=
  numericU157 Numeric.ok_19_157_a4 Numeric.ok_19_157_a3 Numeric.ok_19_157_a2 Numeric.ok_19_157_b4 Numeric.ok_19_157_b3 Numeric.ok_19_157_b2
private theorem mean19_158 : core data19 dataPacked19 158 = true :=
  numericU158 Numeric.ok_19_158_a4 Numeric.ok_19_158_a3 Numeric.ok_19_158_a2 Numeric.ok_19_158_b4 Numeric.ok_19_158_b3 Numeric.ok_19_158_b2
private theorem mean19_159 : core data19 dataPacked19 159 = true :=
  numericU159 Numeric.ok_19_159_a4 Numeric.ok_19_159_a3 Numeric.ok_19_159_a2 Numeric.ok_19_159_b4 Numeric.ok_19_159_b3 Numeric.ok_19_159_b2

theorem spanE19V152 : Segment data19 dataPacked19 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean19_152)
  (single mean19_153))
  (join 154 1 1
  (single mean19_154)
  (single mean19_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean19_156)
  (single mean19_157))
  (join 158 1 1
  (single mean19_158)
  (single mean19_159))))

private theorem mean19_160 : core data19 dataPacked19 160 = true :=
  numericU160 Numeric.ok_19_160_a4 Numeric.ok_19_160_a3 Numeric.ok_19_160_a2 Numeric.ok_19_160_b4 Numeric.ok_19_160_b3 Numeric.ok_19_160_b2
private theorem mean19_161 : core data19 dataPacked19 161 = true :=
  numericU161 Numeric.ok_19_161_a4 Numeric.ok_19_161_a3 Numeric.ok_19_161_a2 Numeric.ok_19_161_b4 Numeric.ok_19_161_b3 Numeric.ok_19_161_b2
private theorem mean19_162 : core data19 dataPacked19 162 = true :=
  numericU162 Numeric.ok_19_162_a4 Numeric.ok_19_162_a3 Numeric.ok_19_162_a2 Numeric.ok_19_162_b4 Numeric.ok_19_162_b3 Numeric.ok_19_162_b2
private theorem mean19_163 : core data19 dataPacked19 163 = true :=
  numericU163 Numeric.ok_19_163_a4 Numeric.ok_19_163_a3 Numeric.ok_19_163_a2 Numeric.ok_19_163_b4 Numeric.ok_19_163_b3 Numeric.ok_19_163_b2
private theorem mean19_164 : core data19 dataPacked19 164 = true :=
  numericU164 Numeric.ok_19_164_a4 Numeric.ok_19_164_a3 Numeric.ok_19_164_a2 Numeric.ok_19_164_b4 Numeric.ok_19_164_b3 Numeric.ok_19_164_b2
private theorem mean19_165 : core data19 dataPacked19 165 = true :=
  numericU165 Numeric.ok_19_165_a4 Numeric.ok_19_165_a3 Numeric.ok_19_165_a2 Numeric.ok_19_165_b4 Numeric.ok_19_165_b3 Numeric.ok_19_165_b2
private theorem mean19_166 : core data19 dataPacked19 166 = true :=
  numericU166 Numeric.ok_19_166_a4 Numeric.ok_19_166_a3 Numeric.ok_19_166_a2 Numeric.ok_19_166_b4 Numeric.ok_19_166_b3 Numeric.ok_19_166_b2
private theorem mean19_167 : core data19 dataPacked19 167 = true :=
  numericU167 Numeric.ok_19_167_a4 Numeric.ok_19_167_a3 Numeric.ok_19_167_a2 Numeric.ok_19_167_b4 Numeric.ok_19_167_b3 Numeric.ok_19_167_b2

theorem spanE19V160 : Segment data19 dataPacked19 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean19_160)
  (single mean19_161))
  (join 162 1 1
  (single mean19_162)
  (single mean19_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean19_164)
  (single mean19_165))
  (join 166 1 1
  (single mean19_166)
  (single mean19_167))))

private theorem mean19_168 : core data19 dataPacked19 168 = true :=
  numericU168 Numeric.ok_19_168_a4 Numeric.ok_19_168_a3 Numeric.ok_19_168_a2 Numeric.ok_19_168_b4 Numeric.ok_19_168_b3 Numeric.ok_19_168_b2
private theorem mean19_169 : core data19 dataPacked19 169 = true :=
  numericU169 Numeric.ok_19_169_a4 Numeric.ok_19_169_a3 Numeric.ok_19_169_a2 Numeric.ok_19_169_b4 Numeric.ok_19_169_b3 Numeric.ok_19_169_b2
private theorem mean19_170 : core data19 dataPacked19 170 = true :=
  numericU170 Numeric.ok_19_170_a4 Numeric.ok_19_170_a3 Numeric.ok_19_170_a2 Numeric.ok_19_170_b4 Numeric.ok_19_170_b3 Numeric.ok_19_170_b2
private theorem mean19_171 : core data19 dataPacked19 171 = true :=
  numericU171 Numeric.ok_19_171_a4 Numeric.ok_19_171_a3 Numeric.ok_19_171_a2 Numeric.ok_19_171_b4 Numeric.ok_19_171_b3 Numeric.ok_19_171_b2
private theorem mean19_172 : core data19 dataPacked19 172 = true :=
  numericU172 Numeric.ok_19_172_a4 Numeric.ok_19_172_a3 Numeric.ok_19_172_a2 Numeric.ok_19_172_b4 Numeric.ok_19_172_b3 Numeric.ok_19_172_b2
private theorem mean19_173 : core data19 dataPacked19 173 = true :=
  numericU173 Numeric.ok_19_173_a4 Numeric.ok_19_173_a3 Numeric.ok_19_173_a2 Numeric.ok_19_173_b4 Numeric.ok_19_173_b3 Numeric.ok_19_173_b2
private theorem mean19_174 : core data19 dataPacked19 174 = true :=
  numericU174 Numeric.ok_19_174_a4 Numeric.ok_19_174_a3 Numeric.ok_19_174_a2 Numeric.ok_19_174_b4 Numeric.ok_19_174_b3 Numeric.ok_19_174_b2
private theorem mean19_175 : core data19 dataPacked19 175 = true :=
  numericU175 Numeric.ok_19_175_a4 Numeric.ok_19_175_a3 Numeric.ok_19_175_a2 Numeric.ok_19_175_b4 Numeric.ok_19_175_b3 Numeric.ok_19_175_b2

theorem spanE19V168 : Segment data19 dataPacked19 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean19_168)
  (single mean19_169))
  (join 170 1 1
  (single mean19_170)
  (single mean19_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean19_172)
  (single mean19_173))
  (join 174 1 1
  (single mean19_174)
  (single mean19_175))))

private theorem mean19_176 : core data19 dataPacked19 176 = true :=
  numericU176 Numeric.ok_19_176_a4 Numeric.ok_19_176_a3 Numeric.ok_19_176_a2 Numeric.ok_19_176_b4 Numeric.ok_19_176_b3 Numeric.ok_19_176_b2
private theorem mean19_177 : core data19 dataPacked19 177 = true :=
  numericU177 Numeric.ok_19_177_a4 Numeric.ok_19_177_a3 Numeric.ok_19_177_a2 Numeric.ok_19_177_b4 Numeric.ok_19_177_b3 Numeric.ok_19_177_b2
private theorem mean19_178 : core data19 dataPacked19 178 = true :=
  numericU178 Numeric.ok_19_178_a4 Numeric.ok_19_178_a3 Numeric.ok_19_178_a2 Numeric.ok_19_178_b4 Numeric.ok_19_178_b3 Numeric.ok_19_178_b2
private theorem mean19_179 : core data19 dataPacked19 179 = true :=
  numericU179 Numeric.ok_19_179_a4 Numeric.ok_19_179_a3 Numeric.ok_19_179_a2 Numeric.ok_19_179_b4 Numeric.ok_19_179_b3 Numeric.ok_19_179_b2
private theorem mean19_180 : core data19 dataPacked19 180 = true :=
  numericU180 Numeric.ok_19_180_a4 Numeric.ok_19_180_a3 Numeric.ok_19_180_a2 Numeric.ok_19_180_b4 Numeric.ok_19_180_b3 Numeric.ok_19_180_b2
private theorem mean19_181 : core data19 dataPacked19 181 = true :=
  numericU181 Numeric.ok_19_181_a4 Numeric.ok_19_181_a3 Numeric.ok_19_181_a2 Numeric.ok_19_181_b4 Numeric.ok_19_181_b3 Numeric.ok_19_181_b2
private theorem mean19_182 : core data19 dataPacked19 182 = true :=
  numericU182 Numeric.ok_19_182_a4 Numeric.ok_19_182_a3 Numeric.ok_19_182_a2 Numeric.ok_19_182_b4 Numeric.ok_19_182_b3 Numeric.ok_19_182_b2
private theorem mean19_183 : core data19 dataPacked19 183 = true :=
  numericU183 Numeric.ok_19_183_a4 Numeric.ok_19_183_a3 Numeric.ok_19_183_a2 Numeric.ok_19_183_b4 Numeric.ok_19_183_b3 Numeric.ok_19_183_b2

theorem spanE19V176 : Segment data19 dataPacked19 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean19_176)
  (single mean19_177))
  (join 178 1 1
  (single mean19_178)
  (single mean19_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean19_180)
  (single mean19_181))
  (join 182 1 1
  (single mean19_182)
  (single mean19_183))))

private theorem mean19_184 : core data19 dataPacked19 184 = true :=
  numericU184 Numeric.ok_19_184_a4 Numeric.ok_19_184_a3 Numeric.ok_19_184_a2 Numeric.ok_19_184_b4 Numeric.ok_19_184_b3 Numeric.ok_19_184_b2
private theorem mean19_185 : core data19 dataPacked19 185 = true :=
  numericU185 Numeric.ok_19_185_a4 Numeric.ok_19_185_a3 Numeric.ok_19_185_a2 Numeric.ok_19_185_b4 Numeric.ok_19_185_b3 Numeric.ok_19_185_b2
private theorem mean19_186 : core data19 dataPacked19 186 = true :=
  numericU186 Numeric.ok_19_186_a4 Numeric.ok_19_186_a3 Numeric.ok_19_186_a2 Numeric.ok_19_186_b4 Numeric.ok_19_186_b3 Numeric.ok_19_186_b2
private theorem mean19_187 : core data19 dataPacked19 187 = true :=
  numericU187 Numeric.ok_19_187_a4 Numeric.ok_19_187_a3 Numeric.ok_19_187_a2 Numeric.ok_19_187_b4 Numeric.ok_19_187_b3 Numeric.ok_19_187_b2
private theorem mean19_188 : core data19 dataPacked19 188 = true :=
  numericU188 Numeric.ok_19_188_a4 Numeric.ok_19_188_a3 Numeric.ok_19_188_a2 Numeric.ok_19_188_b4 Numeric.ok_19_188_b3 Numeric.ok_19_188_b2
private theorem mean19_189 : core data19 dataPacked19 189 = true :=
  numericU189 Numeric.ok_19_189_a4 Numeric.ok_19_189_a3 Numeric.ok_19_189_a2 Numeric.ok_19_189_b4 Numeric.ok_19_189_b3 Numeric.ok_19_189_b2
private theorem mean19_190 : core data19 dataPacked19 190 = true :=
  numericU190 Numeric.ok_19_190_a4 Numeric.ok_19_190_a3 Numeric.ok_19_190_a2 Numeric.ok_19_190_b4 Numeric.ok_19_190_b3 Numeric.ok_19_190_b2
private theorem mean19_191 : core data19 dataPacked19 191 = true :=
  numericU191 Numeric.ok_19_191_a4 Numeric.ok_19_191_a3 Numeric.ok_19_191_a2 Numeric.ok_19_191_b4 Numeric.ok_19_191_b3 Numeric.ok_19_191_b2

theorem spanE19V184 : Segment data19 dataPacked19 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean19_184)
  (single mean19_185))
  (join 186 1 1
  (single mean19_186)
  (single mean19_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean19_188)
  (single mean19_189))
  (join 190 1 1
  (single mean19_190)
  (single mean19_191))))

private theorem mean19_192 : core data19 dataPacked19 192 = true :=
  numericU192 Numeric.ok_19_192_a4 Numeric.ok_19_192_a3 Numeric.ok_19_192_a2 Numeric.ok_19_192_b4 Numeric.ok_19_192_b3 Numeric.ok_19_192_b2
private theorem mean19_193 : core data19 dataPacked19 193 = true :=
  numericU193 Numeric.ok_19_193_a4 Numeric.ok_19_193_a3 Numeric.ok_19_193_a2 Numeric.ok_19_193_b4 Numeric.ok_19_193_b3 Numeric.ok_19_193_b2
private theorem mean19_194 : core data19 dataPacked19 194 = true :=
  numericU194 Numeric.ok_19_194_a4 Numeric.ok_19_194_a3 Numeric.ok_19_194_a2 Numeric.ok_19_194_b4 Numeric.ok_19_194_b3 Numeric.ok_19_194_b2
private theorem mean19_195 : core data19 dataPacked19 195 = true :=
  numericU195 Numeric.ok_19_195_a4 Numeric.ok_19_195_a3 Numeric.ok_19_195_a2 Numeric.ok_19_195_b4 Numeric.ok_19_195_b3 Numeric.ok_19_195_b2
private theorem mean19_196 : core data19 dataPacked19 196 = true :=
  numericU196 Numeric.ok_19_196_a4 Numeric.ok_19_196_a3 Numeric.ok_19_196_a2 Numeric.ok_19_196_b4 Numeric.ok_19_196_b3 Numeric.ok_19_196_b2
private theorem mean19_197 : core data19 dataPacked19 197 = true :=
  numericU197 Numeric.ok_19_197_a4 Numeric.ok_19_197_a3 Numeric.ok_19_197_a2 Numeric.ok_19_197_b4 Numeric.ok_19_197_b3 Numeric.ok_19_197_b2
private theorem mean19_198 : core data19 dataPacked19 198 = true :=
  numericU198 Numeric.ok_19_198_a4 Numeric.ok_19_198_a3 Numeric.ok_19_198_a2 Numeric.ok_19_198_b4 Numeric.ok_19_198_b3 Numeric.ok_19_198_b2
private theorem mean19_199 : core data19 dataPacked19 199 = true :=
  numericU199 Numeric.ok_19_199_a4 Numeric.ok_19_199_a3 Numeric.ok_19_199_a2 Numeric.ok_19_199_b4 Numeric.ok_19_199_b3 Numeric.ok_19_199_b2

theorem spanE19V192 : Segment data19 dataPacked19 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean19_192)
  (single mean19_193))
  (join 194 1 1
  (single mean19_194)
  (single mean19_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean19_196)
  (single mean19_197))
  (join 198 1 1
  (single mean19_198)
  (single mean19_199))))

private theorem mean19_200 : core data19 dataPacked19 200 = true :=
  numericU200 Numeric.ok_19_200_a4 Numeric.ok_19_200_a3 Numeric.ok_19_200_b4 Numeric.ok_19_200_b3
private theorem mean19_201 : core data19 dataPacked19 201 = true :=
  numericU201 Numeric.ok_19_201_a4 Numeric.ok_19_201_a3 Numeric.ok_19_201_b4 Numeric.ok_19_201_b3
private theorem mean19_202 : core data19 dataPacked19 202 = true :=
  numericU202 Numeric.ok_19_202_a4 Numeric.ok_19_202_a3 Numeric.ok_19_202_b4 Numeric.ok_19_202_b3
private theorem mean19_203 : core data19 dataPacked19 203 = true :=
  numericU203 Numeric.ok_19_203_a4 Numeric.ok_19_203_a3 Numeric.ok_19_203_b4 Numeric.ok_19_203_b3
private theorem mean19_204 : core data19 dataPacked19 204 = true :=
  numericU204 Numeric.ok_19_204_a4 Numeric.ok_19_204_a3 Numeric.ok_19_204_b4 Numeric.ok_19_204_b3
private theorem mean19_205 : core data19 dataPacked19 205 = true :=
  numericU205 Numeric.ok_19_205_a4 Numeric.ok_19_205_a3 Numeric.ok_19_205_b4 Numeric.ok_19_205_b3
private theorem mean19_206 : core data19 dataPacked19 206 = true :=
  numericU206 Numeric.ok_19_206_a4 Numeric.ok_19_206_a3 Numeric.ok_19_206_b4 Numeric.ok_19_206_b3
private theorem mean19_207 : core data19 dataPacked19 207 = true :=
  numericU207 Numeric.ok_19_207_a4 Numeric.ok_19_207_a3 Numeric.ok_19_207_b4 Numeric.ok_19_207_b3

theorem spanE19V200 : Segment data19 dataPacked19 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean19_200)
  (single mean19_201))
  (join 202 1 1
  (single mean19_202)
  (single mean19_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean19_204)
  (single mean19_205))
  (join 206 1 1
  (single mean19_206)
  (single mean19_207))))

private theorem mean19_208 : core data19 dataPacked19 208 = true :=
  numericU208 Numeric.ok_19_208_a4 Numeric.ok_19_208_a3 Numeric.ok_19_208_b4 Numeric.ok_19_208_b3
private theorem mean19_209 : core data19 dataPacked19 209 = true :=
  numericU209 Numeric.ok_19_209_a4 Numeric.ok_19_209_a3 Numeric.ok_19_209_b4 Numeric.ok_19_209_b3
private theorem mean19_210 : core data19 dataPacked19 210 = true :=
  numericU210 Numeric.ok_19_210_a4 Numeric.ok_19_210_a3 Numeric.ok_19_210_b4 Numeric.ok_19_210_b3
private theorem mean19_211 : core data19 dataPacked19 211 = true :=
  numericU211 Numeric.ok_19_211_a4 Numeric.ok_19_211_a3 Numeric.ok_19_211_b4 Numeric.ok_19_211_b3
private theorem mean19_212 : core data19 dataPacked19 212 = true :=
  numericU212 Numeric.ok_19_212_a4 Numeric.ok_19_212_a3 Numeric.ok_19_212_b4 Numeric.ok_19_212_b3
private theorem mean19_213 : core data19 dataPacked19 213 = true :=
  numericU213 Numeric.ok_19_213_a4 Numeric.ok_19_213_a3 Numeric.ok_19_213_b4 Numeric.ok_19_213_b3
private theorem mean19_214 : core data19 dataPacked19 214 = true :=
  numericU214 Numeric.ok_19_214_a4 Numeric.ok_19_214_a3 Numeric.ok_19_214_b4 Numeric.ok_19_214_b3
private theorem mean19_215 : core data19 dataPacked19 215 = true :=
  numericU215 Numeric.ok_19_215_a4 Numeric.ok_19_215_a3 Numeric.ok_19_215_b4 Numeric.ok_19_215_b3

theorem spanE19V208 : Segment data19 dataPacked19 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean19_208)
  (single mean19_209))
  (join 210 1 1
  (single mean19_210)
  (single mean19_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean19_212)
  (single mean19_213))
  (join 214 1 1
  (single mean19_214)
  (single mean19_215))))

private theorem mean19_216 : core data19 dataPacked19 216 = true :=
  numericU216 Numeric.ok_19_216_a4 Numeric.ok_19_216_a3 Numeric.ok_19_216_b4 Numeric.ok_19_216_b3
private theorem mean19_217 : core data19 dataPacked19 217 = true :=
  numericU217 Numeric.ok_19_217_a4 Numeric.ok_19_217_a3 Numeric.ok_19_217_b4 Numeric.ok_19_217_b3
private theorem mean19_218 : core data19 dataPacked19 218 = true :=
  numericU218 Numeric.ok_19_218_a4 Numeric.ok_19_218_a3 Numeric.ok_19_218_b4 Numeric.ok_19_218_b3
private theorem mean19_219 : core data19 dataPacked19 219 = true :=
  numericU219 Numeric.ok_19_219_a4 Numeric.ok_19_219_a3 Numeric.ok_19_219_b4 Numeric.ok_19_219_b3
private theorem mean19_220 : core data19 dataPacked19 220 = true :=
  numericU220 Numeric.ok_19_220_a4 Numeric.ok_19_220_a3 Numeric.ok_19_220_b4 Numeric.ok_19_220_b3
private theorem mean19_221 : core data19 dataPacked19 221 = true :=
  numericU221 Numeric.ok_19_221_a4 Numeric.ok_19_221_a3 Numeric.ok_19_221_b4 Numeric.ok_19_221_b3
private theorem mean19_222 : core data19 dataPacked19 222 = true :=
  numericU222 Numeric.ok_19_222_a4 Numeric.ok_19_222_a3 Numeric.ok_19_222_b4 Numeric.ok_19_222_b3
private theorem mean19_223 : core data19 dataPacked19 223 = true :=
  numericU223 Numeric.ok_19_223_a4 Numeric.ok_19_223_a3 Numeric.ok_19_223_b4 Numeric.ok_19_223_b3

theorem spanE19V216 : Segment data19 dataPacked19 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean19_216)
  (single mean19_217))
  (join 218 1 1
  (single mean19_218)
  (single mean19_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean19_220)
  (single mean19_221))
  (join 222 1 1
  (single mean19_222)
  (single mean19_223))))

private theorem mean19_224 : core data19 dataPacked19 224 = true :=
  numericU224 Numeric.ok_19_224_a4 Numeric.ok_19_224_a3 Numeric.ok_19_224_b4 Numeric.ok_19_224_b3
private theorem mean19_225 : core data19 dataPacked19 225 = true :=
  numericU225 Numeric.ok_19_225_a4 Numeric.ok_19_225_a3 Numeric.ok_19_225_b4 Numeric.ok_19_225_b3
private theorem mean19_226 : core data19 dataPacked19 226 = true :=
  numericU226 Numeric.ok_19_226_a4 Numeric.ok_19_226_a3 Numeric.ok_19_226_b4 Numeric.ok_19_226_b3
private theorem mean19_227 : core data19 dataPacked19 227 = true :=
  numericU227 Numeric.ok_19_227_a4 Numeric.ok_19_227_a3 Numeric.ok_19_227_b4 Numeric.ok_19_227_b3
private theorem mean19_228 : core data19 dataPacked19 228 = true :=
  numericU228 Numeric.ok_19_228_a4 Numeric.ok_19_228_a3 Numeric.ok_19_228_b4 Numeric.ok_19_228_b3
private theorem mean19_229 : core data19 dataPacked19 229 = true :=
  numericU229 Numeric.ok_19_229_a4 Numeric.ok_19_229_a3 Numeric.ok_19_229_b4 Numeric.ok_19_229_b3
private theorem mean19_230 : core data19 dataPacked19 230 = true :=
  numericU230 Numeric.ok_19_230_a4 Numeric.ok_19_230_a3 Numeric.ok_19_230_b4 Numeric.ok_19_230_b3
private theorem mean19_231 : core data19 dataPacked19 231 = true :=
  numericU231 Numeric.ok_19_231_a4 Numeric.ok_19_231_a3 Numeric.ok_19_231_b4 Numeric.ok_19_231_b3

theorem spanE19V224 : Segment data19 dataPacked19 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean19_224)
  (single mean19_225))
  (join 226 1 1
  (single mean19_226)
  (single mean19_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean19_228)
  (single mean19_229))
  (join 230 1 1
  (single mean19_230)
  (single mean19_231))))

private theorem mean19_232 : core data19 dataPacked19 232 = true :=
  numericU232 Numeric.ok_19_232_a4 Numeric.ok_19_232_a3 Numeric.ok_19_232_b4 Numeric.ok_19_232_b3
private theorem mean19_233 : core data19 dataPacked19 233 = true :=
  numericU233 Numeric.ok_19_233_a4 Numeric.ok_19_233_a3 Numeric.ok_19_233_b4 Numeric.ok_19_233_b3
private theorem mean19_234 : core data19 dataPacked19 234 = true :=
  numericU234 Numeric.ok_19_234_a4 Numeric.ok_19_234_a3 Numeric.ok_19_234_b4 Numeric.ok_19_234_b3
private theorem mean19_235 : core data19 dataPacked19 235 = true :=
  numericU235 Numeric.ok_19_235_a4 Numeric.ok_19_235_a3 Numeric.ok_19_235_b4 Numeric.ok_19_235_b3
private theorem mean19_236 : core data19 dataPacked19 236 = true :=
  numericU236 Numeric.ok_19_236_a4 Numeric.ok_19_236_a3 Numeric.ok_19_236_b4 Numeric.ok_19_236_b3
private theorem mean19_237 : core data19 dataPacked19 237 = true :=
  numericU237 Numeric.ok_19_237_a4 Numeric.ok_19_237_a3 Numeric.ok_19_237_b4 Numeric.ok_19_237_b3
private theorem mean19_238 : core data19 dataPacked19 238 = true :=
  numericU238 Numeric.ok_19_238_a4 Numeric.ok_19_238_a3 Numeric.ok_19_238_b4 Numeric.ok_19_238_b3
private theorem mean19_239 : core data19 dataPacked19 239 = true :=
  numericU239 Numeric.ok_19_239_a4 Numeric.ok_19_239_a3 Numeric.ok_19_239_b4 Numeric.ok_19_239_b3

theorem spanE19V232 : Segment data19 dataPacked19 232 8 :=
  (join 232 4 4
  (join 232 2 2
  (join 232 1 1
  (single mean19_232)
  (single mean19_233))
  (join 234 1 1
  (single mean19_234)
  (single mean19_235)))
  (join 236 2 2
  (join 236 1 1
  (single mean19_236)
  (single mean19_237))
  (join 238 1 1
  (single mean19_238)
  (single mean19_239))))

private theorem mean19_240 : core data19 dataPacked19 240 = true :=
  numericU240 Numeric.ok_19_240_a4 Numeric.ok_19_240_a3 Numeric.ok_19_240_b4 Numeric.ok_19_240_b3
private theorem mean19_241 : core data19 dataPacked19 241 = true :=
  numericU241 Numeric.ok_19_241_a4 Numeric.ok_19_241_a3 Numeric.ok_19_241_b4 Numeric.ok_19_241_b3
private theorem mean19_242 : core data19 dataPacked19 242 = true :=
  numericU242 Numeric.ok_19_242_a4 Numeric.ok_19_242_a3 Numeric.ok_19_242_b4 Numeric.ok_19_242_b3
private theorem mean19_243 : core data19 dataPacked19 243 = true :=
  numericU243 Numeric.ok_19_243_a4 Numeric.ok_19_243_a3 Numeric.ok_19_243_b4 Numeric.ok_19_243_b3
private theorem mean19_244 : core data19 dataPacked19 244 = true :=
  numericU244 Numeric.ok_19_244_a4 Numeric.ok_19_244_a3 Numeric.ok_19_244_b4 Numeric.ok_19_244_b3
private theorem mean19_245 : core data19 dataPacked19 245 = true :=
  numericU245 Numeric.ok_19_245_a4 Numeric.ok_19_245_a3 Numeric.ok_19_245_b4 Numeric.ok_19_245_b3
private theorem mean19_246 : core data19 dataPacked19 246 = true :=
  numericU246 Numeric.ok_19_246_a4 Numeric.ok_19_246_a3 Numeric.ok_19_246_b4 Numeric.ok_19_246_b3
private theorem mean19_247 : core data19 dataPacked19 247 = true :=
  numericU247 Numeric.ok_19_247_a4 Numeric.ok_19_247_a3 Numeric.ok_19_247_b4 Numeric.ok_19_247_b3

theorem spanE19V240 : Segment data19 dataPacked19 240 8 :=
  (join 240 4 4
  (join 240 2 2
  (join 240 1 1
  (single mean19_240)
  (single mean19_241))
  (join 242 1 1
  (single mean19_242)
  (single mean19_243)))
  (join 244 2 2
  (join 244 1 1
  (single mean19_244)
  (single mean19_245))
  (join 246 1 1
  (single mean19_246)
  (single mean19_247))))


end Reservations.Exterior.CertKernel.Ultra
