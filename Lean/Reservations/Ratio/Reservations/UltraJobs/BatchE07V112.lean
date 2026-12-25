import Reservations.UltraData07
import Reservations.TestU080
import Reservations.TestU160
import Reservations.Numeric.E07V112
import Reservations.Numeric.E07V120
import Reservations.Numeric.E07V128
import Reservations.Numeric.E07V136
import Reservations.Numeric.E07V144
import Reservations.Numeric.E07V152
import Reservations.Numeric.E07V160
import Reservations.Numeric.E07V168
import Reservations.Numeric.E07V176
import Reservations.Numeric.E07V184
import Reservations.Numeric.E07V192
import Reservations.Numeric.E07V200
import Reservations.Numeric.E07V208
import Reservations.Numeric.E07V216
import Reservations.Numeric.E07V224

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean07_112 : core data07 dataPacked07 112 = true :=
  numericU112 Numeric.ok_07_112_a4 Numeric.ok_07_112_a3 Numeric.ok_07_112_a2 Numeric.ok_07_112_b4 Numeric.ok_07_112_b3 Numeric.ok_07_112_b2
private theorem mean07_113 : core data07 dataPacked07 113 = true :=
  numericU113 Numeric.ok_07_113_a4 Numeric.ok_07_113_a3 Numeric.ok_07_113_a2 Numeric.ok_07_113_b4 Numeric.ok_07_113_b3 Numeric.ok_07_113_b2
private theorem mean07_114 : core data07 dataPacked07 114 = true :=
  numericU114 Numeric.ok_07_114_a4 Numeric.ok_07_114_a3 Numeric.ok_07_114_a2 Numeric.ok_07_114_b4 Numeric.ok_07_114_b3 Numeric.ok_07_114_b2
private theorem mean07_115 : core data07 dataPacked07 115 = true :=
  numericU115 Numeric.ok_07_115_a4 Numeric.ok_07_115_a3 Numeric.ok_07_115_a2 Numeric.ok_07_115_b4 Numeric.ok_07_115_b3 Numeric.ok_07_115_b2
private theorem mean07_116 : core data07 dataPacked07 116 = true :=
  numericU116 Numeric.ok_07_116_a4 Numeric.ok_07_116_a3 Numeric.ok_07_116_a2 Numeric.ok_07_116_b4 Numeric.ok_07_116_b3 Numeric.ok_07_116_b2
private theorem mean07_117 : core data07 dataPacked07 117 = true :=
  numericU117 Numeric.ok_07_117_a4 Numeric.ok_07_117_a3 Numeric.ok_07_117_a2 Numeric.ok_07_117_b4 Numeric.ok_07_117_b3 Numeric.ok_07_117_b2
private theorem mean07_118 : core data07 dataPacked07 118 = true :=
  numericU118 Numeric.ok_07_118_a4 Numeric.ok_07_118_a3 Numeric.ok_07_118_a2 Numeric.ok_07_118_b4 Numeric.ok_07_118_b3 Numeric.ok_07_118_b2
private theorem mean07_119 : core data07 dataPacked07 119 = true :=
  numericU119 Numeric.ok_07_119_a4 Numeric.ok_07_119_a3 Numeric.ok_07_119_a2 Numeric.ok_07_119_b4 Numeric.ok_07_119_b3 Numeric.ok_07_119_b2

theorem spanE07V112 : Segment data07 dataPacked07 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean07_112)
  (single mean07_113))
  (join 114 1 1
  (single mean07_114)
  (single mean07_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean07_116)
  (single mean07_117))
  (join 118 1 1
  (single mean07_118)
  (single mean07_119))))

private theorem mean07_120 : core data07 dataPacked07 120 = true :=
  numericU120 Numeric.ok_07_120_a4 Numeric.ok_07_120_a3 Numeric.ok_07_120_a2 Numeric.ok_07_120_b4 Numeric.ok_07_120_b3 Numeric.ok_07_120_b2
private theorem mean07_121 : core data07 dataPacked07 121 = true :=
  numericU121 Numeric.ok_07_121_a4 Numeric.ok_07_121_a3 Numeric.ok_07_121_a2 Numeric.ok_07_121_b4 Numeric.ok_07_121_b3 Numeric.ok_07_121_b2
private theorem mean07_122 : core data07 dataPacked07 122 = true :=
  numericU122 Numeric.ok_07_122_a4 Numeric.ok_07_122_a3 Numeric.ok_07_122_a2 Numeric.ok_07_122_b4 Numeric.ok_07_122_b3 Numeric.ok_07_122_b2
private theorem mean07_123 : core data07 dataPacked07 123 = true :=
  numericU123 Numeric.ok_07_123_a4 Numeric.ok_07_123_a3 Numeric.ok_07_123_a2 Numeric.ok_07_123_b4 Numeric.ok_07_123_b3 Numeric.ok_07_123_b2
private theorem mean07_124 : core data07 dataPacked07 124 = true :=
  numericU124 Numeric.ok_07_124_a4 Numeric.ok_07_124_a3 Numeric.ok_07_124_a2 Numeric.ok_07_124_b4 Numeric.ok_07_124_b3 Numeric.ok_07_124_b2
private theorem mean07_125 : core data07 dataPacked07 125 = true :=
  numericU125 Numeric.ok_07_125_a4 Numeric.ok_07_125_a3 Numeric.ok_07_125_a2 Numeric.ok_07_125_b4 Numeric.ok_07_125_b3 Numeric.ok_07_125_b2
private theorem mean07_126 : core data07 dataPacked07 126 = true :=
  numericU126 Numeric.ok_07_126_a4 Numeric.ok_07_126_a3 Numeric.ok_07_126_a2 Numeric.ok_07_126_b4 Numeric.ok_07_126_b3 Numeric.ok_07_126_b2
private theorem mean07_127 : core data07 dataPacked07 127 = true :=
  numericU127 Numeric.ok_07_127_a4 Numeric.ok_07_127_a3 Numeric.ok_07_127_a2 Numeric.ok_07_127_b4 Numeric.ok_07_127_b3 Numeric.ok_07_127_b2

theorem spanE07V120 : Segment data07 dataPacked07 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean07_120)
  (single mean07_121))
  (join 122 1 1
  (single mean07_122)
  (single mean07_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean07_124)
  (single mean07_125))
  (join 126 1 1
  (single mean07_126)
  (single mean07_127))))

private theorem mean07_128 : core data07 dataPacked07 128 = true :=
  numericU128 Numeric.ok_07_128_a4 Numeric.ok_07_128_a3 Numeric.ok_07_128_a2 Numeric.ok_07_128_b4 Numeric.ok_07_128_b3 Numeric.ok_07_128_b2
private theorem mean07_129 : core data07 dataPacked07 129 = true :=
  numericU129 Numeric.ok_07_129_a4 Numeric.ok_07_129_a3 Numeric.ok_07_129_a2 Numeric.ok_07_129_b4 Numeric.ok_07_129_b3 Numeric.ok_07_129_b2
private theorem mean07_130 : core data07 dataPacked07 130 = true :=
  numericU130 Numeric.ok_07_130_a4 Numeric.ok_07_130_a3 Numeric.ok_07_130_a2 Numeric.ok_07_130_b4 Numeric.ok_07_130_b3 Numeric.ok_07_130_b2
private theorem mean07_131 : core data07 dataPacked07 131 = true :=
  numericU131 Numeric.ok_07_131_a4 Numeric.ok_07_131_a3 Numeric.ok_07_131_a2 Numeric.ok_07_131_b4 Numeric.ok_07_131_b3 Numeric.ok_07_131_b2
private theorem mean07_132 : core data07 dataPacked07 132 = true :=
  numericU132 Numeric.ok_07_132_a4 Numeric.ok_07_132_a3 Numeric.ok_07_132_a2 Numeric.ok_07_132_b4 Numeric.ok_07_132_b3 Numeric.ok_07_132_b2
private theorem mean07_133 : core data07 dataPacked07 133 = true :=
  numericU133 Numeric.ok_07_133_a4 Numeric.ok_07_133_a3 Numeric.ok_07_133_a2 Numeric.ok_07_133_b4 Numeric.ok_07_133_b3 Numeric.ok_07_133_b2
private theorem mean07_134 : core data07 dataPacked07 134 = true :=
  numericU134 Numeric.ok_07_134_a4 Numeric.ok_07_134_a3 Numeric.ok_07_134_a2 Numeric.ok_07_134_b4 Numeric.ok_07_134_b3 Numeric.ok_07_134_b2
private theorem mean07_135 : core data07 dataPacked07 135 = true :=
  numericU135 Numeric.ok_07_135_a4 Numeric.ok_07_135_a3 Numeric.ok_07_135_a2 Numeric.ok_07_135_b4 Numeric.ok_07_135_b3 Numeric.ok_07_135_b2

theorem spanE07V128 : Segment data07 dataPacked07 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean07_128)
  (single mean07_129))
  (join 130 1 1
  (single mean07_130)
  (single mean07_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean07_132)
  (single mean07_133))
  (join 134 1 1
  (single mean07_134)
  (single mean07_135))))

private theorem mean07_136 : core data07 dataPacked07 136 = true :=
  numericU136 Numeric.ok_07_136_a4 Numeric.ok_07_136_a3 Numeric.ok_07_136_a2 Numeric.ok_07_136_b4 Numeric.ok_07_136_b3 Numeric.ok_07_136_b2
private theorem mean07_137 : core data07 dataPacked07 137 = true :=
  numericU137 Numeric.ok_07_137_a4 Numeric.ok_07_137_a3 Numeric.ok_07_137_a2 Numeric.ok_07_137_b4 Numeric.ok_07_137_b3 Numeric.ok_07_137_b2
private theorem mean07_138 : core data07 dataPacked07 138 = true :=
  numericU138 Numeric.ok_07_138_a4 Numeric.ok_07_138_a3 Numeric.ok_07_138_a2 Numeric.ok_07_138_b4 Numeric.ok_07_138_b3 Numeric.ok_07_138_b2
private theorem mean07_139 : core data07 dataPacked07 139 = true :=
  numericU139 Numeric.ok_07_139_a4 Numeric.ok_07_139_a3 Numeric.ok_07_139_a2 Numeric.ok_07_139_b4 Numeric.ok_07_139_b3 Numeric.ok_07_139_b2
private theorem mean07_140 : core data07 dataPacked07 140 = true :=
  numericU140 Numeric.ok_07_140_a4 Numeric.ok_07_140_a3 Numeric.ok_07_140_a2 Numeric.ok_07_140_b4 Numeric.ok_07_140_b3 Numeric.ok_07_140_b2
private theorem mean07_141 : core data07 dataPacked07 141 = true :=
  numericU141 Numeric.ok_07_141_a4 Numeric.ok_07_141_a3 Numeric.ok_07_141_a2 Numeric.ok_07_141_b4 Numeric.ok_07_141_b3 Numeric.ok_07_141_b2
private theorem mean07_142 : core data07 dataPacked07 142 = true :=
  numericU142 Numeric.ok_07_142_a4 Numeric.ok_07_142_a3 Numeric.ok_07_142_a2 Numeric.ok_07_142_b4 Numeric.ok_07_142_b3 Numeric.ok_07_142_b2
private theorem mean07_143 : core data07 dataPacked07 143 = true :=
  numericU143 Numeric.ok_07_143_a4 Numeric.ok_07_143_a3 Numeric.ok_07_143_a2 Numeric.ok_07_143_b4 Numeric.ok_07_143_b3 Numeric.ok_07_143_b2

theorem spanE07V136 : Segment data07 dataPacked07 136 8 :=
  (join 136 4 4
  (join 136 2 2
  (join 136 1 1
  (single mean07_136)
  (single mean07_137))
  (join 138 1 1
  (single mean07_138)
  (single mean07_139)))
  (join 140 2 2
  (join 140 1 1
  (single mean07_140)
  (single mean07_141))
  (join 142 1 1
  (single mean07_142)
  (single mean07_143))))

private theorem mean07_144 : core data07 dataPacked07 144 = true :=
  numericU144 Numeric.ok_07_144_a4 Numeric.ok_07_144_a3 Numeric.ok_07_144_a2 Numeric.ok_07_144_b4 Numeric.ok_07_144_b3 Numeric.ok_07_144_b2
private theorem mean07_145 : core data07 dataPacked07 145 = true :=
  numericU145 Numeric.ok_07_145_a4 Numeric.ok_07_145_a3 Numeric.ok_07_145_a2 Numeric.ok_07_145_b4 Numeric.ok_07_145_b3 Numeric.ok_07_145_b2
private theorem mean07_146 : core data07 dataPacked07 146 = true :=
  numericU146 Numeric.ok_07_146_a4 Numeric.ok_07_146_a3 Numeric.ok_07_146_a2 Numeric.ok_07_146_b4 Numeric.ok_07_146_b3 Numeric.ok_07_146_b2
private theorem mean07_147 : core data07 dataPacked07 147 = true :=
  numericU147 Numeric.ok_07_147_a4 Numeric.ok_07_147_a3 Numeric.ok_07_147_a2 Numeric.ok_07_147_b4 Numeric.ok_07_147_b3 Numeric.ok_07_147_b2
private theorem mean07_148 : core data07 dataPacked07 148 = true :=
  numericU148 Numeric.ok_07_148_a4 Numeric.ok_07_148_a3 Numeric.ok_07_148_a2 Numeric.ok_07_148_b4 Numeric.ok_07_148_b3 Numeric.ok_07_148_b2
private theorem mean07_149 : core data07 dataPacked07 149 = true :=
  numericU149 Numeric.ok_07_149_a4 Numeric.ok_07_149_a3 Numeric.ok_07_149_a2 Numeric.ok_07_149_b4 Numeric.ok_07_149_b3 Numeric.ok_07_149_b2
private theorem mean07_150 : core data07 dataPacked07 150 = true :=
  numericU150 Numeric.ok_07_150_a4 Numeric.ok_07_150_a3 Numeric.ok_07_150_a2 Numeric.ok_07_150_b4 Numeric.ok_07_150_b3 Numeric.ok_07_150_b2
private theorem mean07_151 : core data07 dataPacked07 151 = true :=
  numericU151 Numeric.ok_07_151_a4 Numeric.ok_07_151_a3 Numeric.ok_07_151_a2 Numeric.ok_07_151_b4 Numeric.ok_07_151_b3 Numeric.ok_07_151_b2

theorem spanE07V144 : Segment data07 dataPacked07 144 8 :=
  (join 144 4 4
  (join 144 2 2
  (join 144 1 1
  (single mean07_144)
  (single mean07_145))
  (join 146 1 1
  (single mean07_146)
  (single mean07_147)))
  (join 148 2 2
  (join 148 1 1
  (single mean07_148)
  (single mean07_149))
  (join 150 1 1
  (single mean07_150)
  (single mean07_151))))

private theorem mean07_152 : core data07 dataPacked07 152 = true :=
  numericU152 Numeric.ok_07_152_a4 Numeric.ok_07_152_a3 Numeric.ok_07_152_a2 Numeric.ok_07_152_b4 Numeric.ok_07_152_b3 Numeric.ok_07_152_b2
private theorem mean07_153 : core data07 dataPacked07 153 = true :=
  numericU153 Numeric.ok_07_153_a4 Numeric.ok_07_153_a3 Numeric.ok_07_153_a2 Numeric.ok_07_153_b4 Numeric.ok_07_153_b3 Numeric.ok_07_153_b2
private theorem mean07_154 : core data07 dataPacked07 154 = true :=
  numericU154 Numeric.ok_07_154_a4 Numeric.ok_07_154_a3 Numeric.ok_07_154_a2 Numeric.ok_07_154_b4 Numeric.ok_07_154_b3 Numeric.ok_07_154_b2
private theorem mean07_155 : core data07 dataPacked07 155 = true :=
  numericU155 Numeric.ok_07_155_a4 Numeric.ok_07_155_a3 Numeric.ok_07_155_a2 Numeric.ok_07_155_b4 Numeric.ok_07_155_b3 Numeric.ok_07_155_b2
private theorem mean07_156 : core data07 dataPacked07 156 = true :=
  numericU156 Numeric.ok_07_156_a4 Numeric.ok_07_156_a3 Numeric.ok_07_156_a2 Numeric.ok_07_156_b4 Numeric.ok_07_156_b3 Numeric.ok_07_156_b2
private theorem mean07_157 : core data07 dataPacked07 157 = true :=
  numericU157 Numeric.ok_07_157_a4 Numeric.ok_07_157_a3 Numeric.ok_07_157_a2 Numeric.ok_07_157_b4 Numeric.ok_07_157_b3 Numeric.ok_07_157_b2
private theorem mean07_158 : core data07 dataPacked07 158 = true :=
  numericU158 Numeric.ok_07_158_a4 Numeric.ok_07_158_a3 Numeric.ok_07_158_a2 Numeric.ok_07_158_b4 Numeric.ok_07_158_b3 Numeric.ok_07_158_b2
private theorem mean07_159 : core data07 dataPacked07 159 = true :=
  numericU159 Numeric.ok_07_159_a4 Numeric.ok_07_159_a3 Numeric.ok_07_159_a2 Numeric.ok_07_159_b4 Numeric.ok_07_159_b3 Numeric.ok_07_159_b2

theorem spanE07V152 : Segment data07 dataPacked07 152 8 :=
  (join 152 4 4
  (join 152 2 2
  (join 152 1 1
  (single mean07_152)
  (single mean07_153))
  (join 154 1 1
  (single mean07_154)
  (single mean07_155)))
  (join 156 2 2
  (join 156 1 1
  (single mean07_156)
  (single mean07_157))
  (join 158 1 1
  (single mean07_158)
  (single mean07_159))))

private theorem mean07_160 : core data07 dataPacked07 160 = true :=
  numericU160 Numeric.ok_07_160_a4 Numeric.ok_07_160_a3 Numeric.ok_07_160_a2 Numeric.ok_07_160_b4 Numeric.ok_07_160_b3 Numeric.ok_07_160_b2
private theorem mean07_161 : core data07 dataPacked07 161 = true :=
  numericU161 Numeric.ok_07_161_a4 Numeric.ok_07_161_a3 Numeric.ok_07_161_a2 Numeric.ok_07_161_b4 Numeric.ok_07_161_b3 Numeric.ok_07_161_b2
private theorem mean07_162 : core data07 dataPacked07 162 = true :=
  numericU162 Numeric.ok_07_162_a4 Numeric.ok_07_162_a3 Numeric.ok_07_162_a2 Numeric.ok_07_162_b4 Numeric.ok_07_162_b3 Numeric.ok_07_162_b2
private theorem mean07_163 : core data07 dataPacked07 163 = true :=
  numericU163 Numeric.ok_07_163_a4 Numeric.ok_07_163_a3 Numeric.ok_07_163_a2 Numeric.ok_07_163_b4 Numeric.ok_07_163_b3 Numeric.ok_07_163_b2
private theorem mean07_164 : core data07 dataPacked07 164 = true :=
  numericU164 Numeric.ok_07_164_a4 Numeric.ok_07_164_a3 Numeric.ok_07_164_a2 Numeric.ok_07_164_b4 Numeric.ok_07_164_b3 Numeric.ok_07_164_b2
private theorem mean07_165 : core data07 dataPacked07 165 = true :=
  numericU165 Numeric.ok_07_165_a4 Numeric.ok_07_165_a3 Numeric.ok_07_165_a2 Numeric.ok_07_165_b4 Numeric.ok_07_165_b3 Numeric.ok_07_165_b2
private theorem mean07_166 : core data07 dataPacked07 166 = true :=
  numericU166 Numeric.ok_07_166_a4 Numeric.ok_07_166_a3 Numeric.ok_07_166_a2 Numeric.ok_07_166_b4 Numeric.ok_07_166_b3 Numeric.ok_07_166_b2
private theorem mean07_167 : core data07 dataPacked07 167 = true :=
  numericU167 Numeric.ok_07_167_a4 Numeric.ok_07_167_a3 Numeric.ok_07_167_a2 Numeric.ok_07_167_b4 Numeric.ok_07_167_b3 Numeric.ok_07_167_b2

theorem spanE07V160 : Segment data07 dataPacked07 160 8 :=
  (join 160 4 4
  (join 160 2 2
  (join 160 1 1
  (single mean07_160)
  (single mean07_161))
  (join 162 1 1
  (single mean07_162)
  (single mean07_163)))
  (join 164 2 2
  (join 164 1 1
  (single mean07_164)
  (single mean07_165))
  (join 166 1 1
  (single mean07_166)
  (single mean07_167))))

private theorem mean07_168 : core data07 dataPacked07 168 = true :=
  numericU168 Numeric.ok_07_168_a4 Numeric.ok_07_168_a3 Numeric.ok_07_168_a2 Numeric.ok_07_168_b4 Numeric.ok_07_168_b3 Numeric.ok_07_168_b2
private theorem mean07_169 : core data07 dataPacked07 169 = true :=
  numericU169 Numeric.ok_07_169_a4 Numeric.ok_07_169_a3 Numeric.ok_07_169_a2 Numeric.ok_07_169_b4 Numeric.ok_07_169_b3 Numeric.ok_07_169_b2
private theorem mean07_170 : core data07 dataPacked07 170 = true :=
  numericU170 Numeric.ok_07_170_a4 Numeric.ok_07_170_a3 Numeric.ok_07_170_a2 Numeric.ok_07_170_b4 Numeric.ok_07_170_b3 Numeric.ok_07_170_b2
private theorem mean07_171 : core data07 dataPacked07 171 = true :=
  numericU171 Numeric.ok_07_171_a4 Numeric.ok_07_171_a3 Numeric.ok_07_171_a2 Numeric.ok_07_171_b4 Numeric.ok_07_171_b3 Numeric.ok_07_171_b2
private theorem mean07_172 : core data07 dataPacked07 172 = true :=
  numericU172 Numeric.ok_07_172_a4 Numeric.ok_07_172_a3 Numeric.ok_07_172_a2 Numeric.ok_07_172_b4 Numeric.ok_07_172_b3 Numeric.ok_07_172_b2
private theorem mean07_173 : core data07 dataPacked07 173 = true :=
  numericU173 Numeric.ok_07_173_a4 Numeric.ok_07_173_a3 Numeric.ok_07_173_a2 Numeric.ok_07_173_b4 Numeric.ok_07_173_b3 Numeric.ok_07_173_b2
private theorem mean07_174 : core data07 dataPacked07 174 = true :=
  numericU174 Numeric.ok_07_174_a4 Numeric.ok_07_174_a3 Numeric.ok_07_174_a2 Numeric.ok_07_174_b4 Numeric.ok_07_174_b3 Numeric.ok_07_174_b2
private theorem mean07_175 : core data07 dataPacked07 175 = true :=
  numericU175 Numeric.ok_07_175_a4 Numeric.ok_07_175_a3 Numeric.ok_07_175_a2 Numeric.ok_07_175_b4 Numeric.ok_07_175_b3 Numeric.ok_07_175_b2

theorem spanE07V168 : Segment data07 dataPacked07 168 8 :=
  (join 168 4 4
  (join 168 2 2
  (join 168 1 1
  (single mean07_168)
  (single mean07_169))
  (join 170 1 1
  (single mean07_170)
  (single mean07_171)))
  (join 172 2 2
  (join 172 1 1
  (single mean07_172)
  (single mean07_173))
  (join 174 1 1
  (single mean07_174)
  (single mean07_175))))

private theorem mean07_176 : core data07 dataPacked07 176 = true :=
  numericU176 Numeric.ok_07_176_a4 Numeric.ok_07_176_a3 Numeric.ok_07_176_a2 Numeric.ok_07_176_b4 Numeric.ok_07_176_b3 Numeric.ok_07_176_b2
private theorem mean07_177 : core data07 dataPacked07 177 = true :=
  numericU177 Numeric.ok_07_177_a4 Numeric.ok_07_177_a3 Numeric.ok_07_177_a2 Numeric.ok_07_177_b4 Numeric.ok_07_177_b3 Numeric.ok_07_177_b2
private theorem mean07_178 : core data07 dataPacked07 178 = true :=
  numericU178 Numeric.ok_07_178_a4 Numeric.ok_07_178_a3 Numeric.ok_07_178_a2 Numeric.ok_07_178_b4 Numeric.ok_07_178_b3 Numeric.ok_07_178_b2
private theorem mean07_179 : core data07 dataPacked07 179 = true :=
  numericU179 Numeric.ok_07_179_a4 Numeric.ok_07_179_a3 Numeric.ok_07_179_a2 Numeric.ok_07_179_b4 Numeric.ok_07_179_b3 Numeric.ok_07_179_b2
private theorem mean07_180 : core data07 dataPacked07 180 = true :=
  numericU180 Numeric.ok_07_180_a4 Numeric.ok_07_180_a3 Numeric.ok_07_180_a2 Numeric.ok_07_180_b4 Numeric.ok_07_180_b3 Numeric.ok_07_180_b2
private theorem mean07_181 : core data07 dataPacked07 181 = true :=
  numericU181 Numeric.ok_07_181_a4 Numeric.ok_07_181_a3 Numeric.ok_07_181_a2 Numeric.ok_07_181_b4 Numeric.ok_07_181_b3 Numeric.ok_07_181_b2
private theorem mean07_182 : core data07 dataPacked07 182 = true :=
  numericU182 Numeric.ok_07_182_a4 Numeric.ok_07_182_a3 Numeric.ok_07_182_a2 Numeric.ok_07_182_b4 Numeric.ok_07_182_b3 Numeric.ok_07_182_b2
private theorem mean07_183 : core data07 dataPacked07 183 = true :=
  numericU183 Numeric.ok_07_183_a4 Numeric.ok_07_183_a3 Numeric.ok_07_183_a2 Numeric.ok_07_183_b4 Numeric.ok_07_183_b3 Numeric.ok_07_183_b2

theorem spanE07V176 : Segment data07 dataPacked07 176 8 :=
  (join 176 4 4
  (join 176 2 2
  (join 176 1 1
  (single mean07_176)
  (single mean07_177))
  (join 178 1 1
  (single mean07_178)
  (single mean07_179)))
  (join 180 2 2
  (join 180 1 1
  (single mean07_180)
  (single mean07_181))
  (join 182 1 1
  (single mean07_182)
  (single mean07_183))))

private theorem mean07_184 : core data07 dataPacked07 184 = true :=
  numericU184 Numeric.ok_07_184_a4 Numeric.ok_07_184_a3 Numeric.ok_07_184_a2 Numeric.ok_07_184_b4 Numeric.ok_07_184_b3 Numeric.ok_07_184_b2
private theorem mean07_185 : core data07 dataPacked07 185 = true :=
  numericU185 Numeric.ok_07_185_a4 Numeric.ok_07_185_a3 Numeric.ok_07_185_a2 Numeric.ok_07_185_b4 Numeric.ok_07_185_b3 Numeric.ok_07_185_b2
private theorem mean07_186 : core data07 dataPacked07 186 = true :=
  numericU186 Numeric.ok_07_186_a4 Numeric.ok_07_186_a3 Numeric.ok_07_186_a2 Numeric.ok_07_186_b4 Numeric.ok_07_186_b3 Numeric.ok_07_186_b2
private theorem mean07_187 : core data07 dataPacked07 187 = true :=
  numericU187 Numeric.ok_07_187_a4 Numeric.ok_07_187_a3 Numeric.ok_07_187_a2 Numeric.ok_07_187_b4 Numeric.ok_07_187_b3 Numeric.ok_07_187_b2
private theorem mean07_188 : core data07 dataPacked07 188 = true :=
  numericU188 Numeric.ok_07_188_a4 Numeric.ok_07_188_a3 Numeric.ok_07_188_a2 Numeric.ok_07_188_b4 Numeric.ok_07_188_b3 Numeric.ok_07_188_b2
private theorem mean07_189 : core data07 dataPacked07 189 = true :=
  numericU189 Numeric.ok_07_189_a4 Numeric.ok_07_189_a3 Numeric.ok_07_189_a2 Numeric.ok_07_189_b4 Numeric.ok_07_189_b3 Numeric.ok_07_189_b2
private theorem mean07_190 : core data07 dataPacked07 190 = true :=
  numericU190 Numeric.ok_07_190_a4 Numeric.ok_07_190_a3 Numeric.ok_07_190_a2 Numeric.ok_07_190_b4 Numeric.ok_07_190_b3 Numeric.ok_07_190_b2
private theorem mean07_191 : core data07 dataPacked07 191 = true :=
  numericU191 Numeric.ok_07_191_a4 Numeric.ok_07_191_a3 Numeric.ok_07_191_a2 Numeric.ok_07_191_b4 Numeric.ok_07_191_b3 Numeric.ok_07_191_b2

theorem spanE07V184 : Segment data07 dataPacked07 184 8 :=
  (join 184 4 4
  (join 184 2 2
  (join 184 1 1
  (single mean07_184)
  (single mean07_185))
  (join 186 1 1
  (single mean07_186)
  (single mean07_187)))
  (join 188 2 2
  (join 188 1 1
  (single mean07_188)
  (single mean07_189))
  (join 190 1 1
  (single mean07_190)
  (single mean07_191))))

private theorem mean07_192 : core data07 dataPacked07 192 = true :=
  numericU192 Numeric.ok_07_192_a4 Numeric.ok_07_192_a3 Numeric.ok_07_192_a2 Numeric.ok_07_192_b4 Numeric.ok_07_192_b3 Numeric.ok_07_192_b2
private theorem mean07_193 : core data07 dataPacked07 193 = true :=
  numericU193 Numeric.ok_07_193_a4 Numeric.ok_07_193_a3 Numeric.ok_07_193_a2 Numeric.ok_07_193_b4 Numeric.ok_07_193_b3 Numeric.ok_07_193_b2
private theorem mean07_194 : core data07 dataPacked07 194 = true :=
  numericU194 Numeric.ok_07_194_a4 Numeric.ok_07_194_a3 Numeric.ok_07_194_a2 Numeric.ok_07_194_b4 Numeric.ok_07_194_b3 Numeric.ok_07_194_b2
private theorem mean07_195 : core data07 dataPacked07 195 = true :=
  numericU195 Numeric.ok_07_195_a4 Numeric.ok_07_195_a3 Numeric.ok_07_195_a2 Numeric.ok_07_195_b4 Numeric.ok_07_195_b3 Numeric.ok_07_195_b2
private theorem mean07_196 : core data07 dataPacked07 196 = true :=
  numericU196 Numeric.ok_07_196_a4 Numeric.ok_07_196_a3 Numeric.ok_07_196_a2 Numeric.ok_07_196_b4 Numeric.ok_07_196_b3 Numeric.ok_07_196_b2
private theorem mean07_197 : core data07 dataPacked07 197 = true :=
  numericU197 Numeric.ok_07_197_a4 Numeric.ok_07_197_a3 Numeric.ok_07_197_a2 Numeric.ok_07_197_b4 Numeric.ok_07_197_b3 Numeric.ok_07_197_b2
private theorem mean07_198 : core data07 dataPacked07 198 = true :=
  numericU198 Numeric.ok_07_198_a4 Numeric.ok_07_198_a3 Numeric.ok_07_198_a2 Numeric.ok_07_198_b4 Numeric.ok_07_198_b3 Numeric.ok_07_198_b2
private theorem mean07_199 : core data07 dataPacked07 199 = true :=
  numericU199 Numeric.ok_07_199_a4 Numeric.ok_07_199_a3 Numeric.ok_07_199_a2 Numeric.ok_07_199_b4 Numeric.ok_07_199_b3 Numeric.ok_07_199_b2

theorem spanE07V192 : Segment data07 dataPacked07 192 8 :=
  (join 192 4 4
  (join 192 2 2
  (join 192 1 1
  (single mean07_192)
  (single mean07_193))
  (join 194 1 1
  (single mean07_194)
  (single mean07_195)))
  (join 196 2 2
  (join 196 1 1
  (single mean07_196)
  (single mean07_197))
  (join 198 1 1
  (single mean07_198)
  (single mean07_199))))

private theorem mean07_200 : core data07 dataPacked07 200 = true :=
  numericU200 Numeric.ok_07_200_a4 Numeric.ok_07_200_a3 Numeric.ok_07_200_b4 Numeric.ok_07_200_b3
private theorem mean07_201 : core data07 dataPacked07 201 = true :=
  numericU201 Numeric.ok_07_201_a4 Numeric.ok_07_201_a3 Numeric.ok_07_201_b4 Numeric.ok_07_201_b3
private theorem mean07_202 : core data07 dataPacked07 202 = true :=
  numericU202 Numeric.ok_07_202_a4 Numeric.ok_07_202_a3 Numeric.ok_07_202_b4 Numeric.ok_07_202_b3
private theorem mean07_203 : core data07 dataPacked07 203 = true :=
  numericU203 Numeric.ok_07_203_a4 Numeric.ok_07_203_a3 Numeric.ok_07_203_b4 Numeric.ok_07_203_b3
private theorem mean07_204 : core data07 dataPacked07 204 = true :=
  numericU204 Numeric.ok_07_204_a4 Numeric.ok_07_204_a3 Numeric.ok_07_204_b4 Numeric.ok_07_204_b3
private theorem mean07_205 : core data07 dataPacked07 205 = true :=
  numericU205 Numeric.ok_07_205_a4 Numeric.ok_07_205_a3 Numeric.ok_07_205_b4 Numeric.ok_07_205_b3
private theorem mean07_206 : core data07 dataPacked07 206 = true :=
  numericU206 Numeric.ok_07_206_a4 Numeric.ok_07_206_a3 Numeric.ok_07_206_b4 Numeric.ok_07_206_b3
private theorem mean07_207 : core data07 dataPacked07 207 = true :=
  numericU207 Numeric.ok_07_207_a4 Numeric.ok_07_207_a3 Numeric.ok_07_207_b4 Numeric.ok_07_207_b3

theorem spanE07V200 : Segment data07 dataPacked07 200 8 :=
  (join 200 4 4
  (join 200 2 2
  (join 200 1 1
  (single mean07_200)
  (single mean07_201))
  (join 202 1 1
  (single mean07_202)
  (single mean07_203)))
  (join 204 2 2
  (join 204 1 1
  (single mean07_204)
  (single mean07_205))
  (join 206 1 1
  (single mean07_206)
  (single mean07_207))))

private theorem mean07_208 : core data07 dataPacked07 208 = true :=
  numericU208 Numeric.ok_07_208_a4 Numeric.ok_07_208_a3 Numeric.ok_07_208_b4 Numeric.ok_07_208_b3
private theorem mean07_209 : core data07 dataPacked07 209 = true :=
  numericU209 Numeric.ok_07_209_a4 Numeric.ok_07_209_a3 Numeric.ok_07_209_b4 Numeric.ok_07_209_b3
private theorem mean07_210 : core data07 dataPacked07 210 = true :=
  numericU210 Numeric.ok_07_210_a4 Numeric.ok_07_210_a3 Numeric.ok_07_210_b4 Numeric.ok_07_210_b3
private theorem mean07_211 : core data07 dataPacked07 211 = true :=
  numericU211 Numeric.ok_07_211_a4 Numeric.ok_07_211_a3 Numeric.ok_07_211_b4 Numeric.ok_07_211_b3
private theorem mean07_212 : core data07 dataPacked07 212 = true :=
  numericU212 Numeric.ok_07_212_a4 Numeric.ok_07_212_a3 Numeric.ok_07_212_b4 Numeric.ok_07_212_b3
private theorem mean07_213 : core data07 dataPacked07 213 = true :=
  numericU213 Numeric.ok_07_213_a4 Numeric.ok_07_213_a3 Numeric.ok_07_213_b4 Numeric.ok_07_213_b3
private theorem mean07_214 : core data07 dataPacked07 214 = true :=
  numericU214 Numeric.ok_07_214_a4 Numeric.ok_07_214_a3 Numeric.ok_07_214_b4 Numeric.ok_07_214_b3
private theorem mean07_215 : core data07 dataPacked07 215 = true :=
  numericU215 Numeric.ok_07_215_a4 Numeric.ok_07_215_a3 Numeric.ok_07_215_b4 Numeric.ok_07_215_b3

theorem spanE07V208 : Segment data07 dataPacked07 208 8 :=
  (join 208 4 4
  (join 208 2 2
  (join 208 1 1
  (single mean07_208)
  (single mean07_209))
  (join 210 1 1
  (single mean07_210)
  (single mean07_211)))
  (join 212 2 2
  (join 212 1 1
  (single mean07_212)
  (single mean07_213))
  (join 214 1 1
  (single mean07_214)
  (single mean07_215))))

private theorem mean07_216 : core data07 dataPacked07 216 = true :=
  numericU216 Numeric.ok_07_216_a4 Numeric.ok_07_216_a3 Numeric.ok_07_216_b4 Numeric.ok_07_216_b3
private theorem mean07_217 : core data07 dataPacked07 217 = true :=
  numericU217 Numeric.ok_07_217_a4 Numeric.ok_07_217_a3 Numeric.ok_07_217_b4 Numeric.ok_07_217_b3
private theorem mean07_218 : core data07 dataPacked07 218 = true :=
  numericU218 Numeric.ok_07_218_a4 Numeric.ok_07_218_a3 Numeric.ok_07_218_b4 Numeric.ok_07_218_b3
private theorem mean07_219 : core data07 dataPacked07 219 = true :=
  numericU219 Numeric.ok_07_219_a4 Numeric.ok_07_219_a3 Numeric.ok_07_219_b4 Numeric.ok_07_219_b3
private theorem mean07_220 : core data07 dataPacked07 220 = true :=
  numericU220 Numeric.ok_07_220_a4 Numeric.ok_07_220_a3 Numeric.ok_07_220_b4 Numeric.ok_07_220_b3
private theorem mean07_221 : core data07 dataPacked07 221 = true :=
  numericU221 Numeric.ok_07_221_a4 Numeric.ok_07_221_a3 Numeric.ok_07_221_b4 Numeric.ok_07_221_b3
private theorem mean07_222 : core data07 dataPacked07 222 = true :=
  numericU222 Numeric.ok_07_222_a4 Numeric.ok_07_222_a3 Numeric.ok_07_222_b4 Numeric.ok_07_222_b3
private theorem mean07_223 : core data07 dataPacked07 223 = true :=
  numericU223 Numeric.ok_07_223_a4 Numeric.ok_07_223_a3 Numeric.ok_07_223_b4 Numeric.ok_07_223_b3

theorem spanE07V216 : Segment data07 dataPacked07 216 8 :=
  (join 216 4 4
  (join 216 2 2
  (join 216 1 1
  (single mean07_216)
  (single mean07_217))
  (join 218 1 1
  (single mean07_218)
  (single mean07_219)))
  (join 220 2 2
  (join 220 1 1
  (single mean07_220)
  (single mean07_221))
  (join 222 1 1
  (single mean07_222)
  (single mean07_223))))

private theorem mean07_224 : core data07 dataPacked07 224 = true :=
  numericU224 Numeric.ok_07_224_a4 Numeric.ok_07_224_a3 Numeric.ok_07_224_b4 Numeric.ok_07_224_b3
private theorem mean07_225 : core data07 dataPacked07 225 = true :=
  numericU225 Numeric.ok_07_225_a4 Numeric.ok_07_225_a3 Numeric.ok_07_225_b4 Numeric.ok_07_225_b3
private theorem mean07_226 : core data07 dataPacked07 226 = true :=
  numericU226 Numeric.ok_07_226_a4 Numeric.ok_07_226_a3 Numeric.ok_07_226_b4 Numeric.ok_07_226_b3
private theorem mean07_227 : core data07 dataPacked07 227 = true :=
  numericU227 Numeric.ok_07_227_a4 Numeric.ok_07_227_a3 Numeric.ok_07_227_b4 Numeric.ok_07_227_b3
private theorem mean07_228 : core data07 dataPacked07 228 = true :=
  numericU228 Numeric.ok_07_228_a4 Numeric.ok_07_228_a3 Numeric.ok_07_228_b4 Numeric.ok_07_228_b3
private theorem mean07_229 : core data07 dataPacked07 229 = true :=
  numericU229 Numeric.ok_07_229_a4 Numeric.ok_07_229_a3 Numeric.ok_07_229_b4 Numeric.ok_07_229_b3
private theorem mean07_230 : core data07 dataPacked07 230 = true :=
  numericU230 Numeric.ok_07_230_a4 Numeric.ok_07_230_a3 Numeric.ok_07_230_b4 Numeric.ok_07_230_b3
private theorem mean07_231 : core data07 dataPacked07 231 = true :=
  numericU231 Numeric.ok_07_231_a4 Numeric.ok_07_231_a3 Numeric.ok_07_231_b4 Numeric.ok_07_231_b3

theorem spanE07V224 : Segment data07 dataPacked07 224 8 :=
  (join 224 4 4
  (join 224 2 2
  (join 224 1 1
  (single mean07_224)
  (single mean07_225))
  (join 226 1 1
  (single mean07_226)
  (single mean07_227)))
  (join 228 2 2
  (join 228 1 1
  (single mean07_228)
  (single mean07_229))
  (join 230 1 1
  (single mean07_230)
  (single mean07_231))))


end Reservations.Exterior.CertKernel.Ultra
