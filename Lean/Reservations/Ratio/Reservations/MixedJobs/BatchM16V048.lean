import Reservations.MixVerify16
import Reservations.TestM000
import Reservations.TestM080
import Reservations.TestS080
import Reservations.NumericMix.M16V048
import Reservations.NumericMix.M16V056
import Reservations.NumericMix.M16V064
import Reservations.NumericMix.M16V080
import Reservations.NumericMix.M16V088
import Reservations.NumericMix.M16V096
import Reservations.NumericMix.M16V112
import Reservations.NumericMix.M16V120
import Reservations.NumericMix.M16V128

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean16_048 : tested data16 dataPacked16 false 48 = true :=
  numericM048 Numeric.ok_16_048_a4 Numeric.ok_16_048_a3 Numeric.ok_16_048_a2 Numeric.ok_16_048_a1
private theorem mean16_049 : tested data16 dataPacked16 false 49 = true :=
  numericM049 Numeric.ok_16_049_a4 Numeric.ok_16_049_a3 Numeric.ok_16_049_a2 Numeric.ok_16_049_a1
private theorem mean16_050 : tested data16 dataPacked16 false 50 = true :=
  numericM050 Numeric.ok_16_050_a4 Numeric.ok_16_050_a3 Numeric.ok_16_050_a2 Numeric.ok_16_050_a1
private theorem mean16_051 : tested data16 dataPacked16 false 51 = true :=
  numericM051 Numeric.ok_16_051_a4 Numeric.ok_16_051_a3 Numeric.ok_16_051_a2 Numeric.ok_16_051_a1
private theorem mean16_052 : tested data16 dataPacked16 false 52 = true :=
  numericM052 Numeric.ok_16_052_a4 Numeric.ok_16_052_a3 Numeric.ok_16_052_a2 Numeric.ok_16_052_a1
private theorem mean16_053 : tested data16 dataPacked16 false 53 = true :=
  numericM053 Numeric.ok_16_053_a4 Numeric.ok_16_053_a3 Numeric.ok_16_053_a2 Numeric.ok_16_053_a1
private theorem mean16_054 : tested data16 dataPacked16 false 54 = true :=
  numericM054 Numeric.ok_16_054_a4 Numeric.ok_16_054_a3 Numeric.ok_16_054_a2 Numeric.ok_16_054_a1
private theorem mean16_055 : tested data16 dataPacked16 false 55 = true :=
  numericM055 Numeric.ok_16_055_a4 Numeric.ok_16_055_a3 Numeric.ok_16_055_a2 Numeric.ok_16_055_a1

theorem spanM16V048 : Segment data16 dataPacked16 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean16_048)
  (single mean16_049))
  (join 50 1 1
  (single mean16_050)
  (single mean16_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean16_052)
  (single mean16_053))
  (join 54 1 1
  (single mean16_054)
  (single mean16_055))))

private theorem mean16_056 : tested data16 dataPacked16 false 56 = true :=
  numericM056 Numeric.ok_16_056_a4 Numeric.ok_16_056_a3 Numeric.ok_16_056_a2 Numeric.ok_16_056_a1
private theorem mean16_057 : tested data16 dataPacked16 false 57 = true :=
  numericM057 Numeric.ok_16_057_a4 Numeric.ok_16_057_a3 Numeric.ok_16_057_a2 Numeric.ok_16_057_a1
private theorem mean16_058 : tested data16 dataPacked16 false 58 = true :=
  numericM058 Numeric.ok_16_058_a4 Numeric.ok_16_058_a3 Numeric.ok_16_058_a2 Numeric.ok_16_058_a1
private theorem mean16_059 : tested data16 dataPacked16 false 59 = true :=
  numericM059 Numeric.ok_16_059_a4 Numeric.ok_16_059_a3 Numeric.ok_16_059_a2 Numeric.ok_16_059_a1
private theorem mean16_060 : tested data16 dataPacked16 false 60 = true :=
  numericM060 Numeric.ok_16_060_a4 Numeric.ok_16_060_a3 Numeric.ok_16_060_a2 Numeric.ok_16_060_a1
private theorem mean16_061 : tested data16 dataPacked16 false 61 = true :=
  numericM061 Numeric.ok_16_061_a4 Numeric.ok_16_061_a3 Numeric.ok_16_061_a2 Numeric.ok_16_061_a1
private theorem mean16_062 : tested data16 dataPacked16 false 62 = true :=
  numericM062 Numeric.ok_16_062_a4 Numeric.ok_16_062_a3 Numeric.ok_16_062_a2 Numeric.ok_16_062_a1
private theorem mean16_063 : tested data16 dataPacked16 false 63 = true :=
  numericM063 Numeric.ok_16_063_a4 Numeric.ok_16_063_a3 Numeric.ok_16_063_a2 Numeric.ok_16_063_a1

theorem spanM16V056 : Segment data16 dataPacked16 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean16_056)
  (single mean16_057))
  (join 58 1 1
  (single mean16_058)
  (single mean16_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean16_060)
  (single mean16_061))
  (join 62 1 1
  (single mean16_062)
  (single mean16_063))))

private theorem mean16_064 : tested data16 dataPacked16 false 64 = true :=
  numericM064 Numeric.ok_16_064_a4 Numeric.ok_16_064_a3 Numeric.ok_16_064_a2 Numeric.ok_16_064_a1
private theorem mean16_065 : tested data16 dataPacked16 false 65 = true :=
  numericM065 Numeric.ok_16_065_a4 Numeric.ok_16_065_a3 Numeric.ok_16_065_a2 Numeric.ok_16_065_a1
private theorem mean16_066 : tested data16 dataPacked16 false 66 = true :=
  numericM066 Numeric.ok_16_066_a4 Numeric.ok_16_066_a3 Numeric.ok_16_066_a2 Numeric.ok_16_066_a1
private theorem mean16_067 : tested data16 dataPacked16 false 67 = true :=
  numericM067 Numeric.ok_16_067_a4 Numeric.ok_16_067_a3 Numeric.ok_16_067_a2 Numeric.ok_16_067_a1
private theorem mean16_068 : tested data16 dataPacked16 false 68 = true :=
  numericM068 Numeric.ok_16_068_a4 Numeric.ok_16_068_a3 Numeric.ok_16_068_a2 Numeric.ok_16_068_a1
private theorem mean16_069 : tested data16 dataPacked16 false 69 = true :=
  numericM069 Numeric.ok_16_069_a4 Numeric.ok_16_069_a3 Numeric.ok_16_069_a2 Numeric.ok_16_069_a1
private theorem mean16_070 : tested data16 dataPacked16 false 70 = true :=
  numericM070 Numeric.ok_16_070_a4 Numeric.ok_16_070_a3 Numeric.ok_16_070_a2 Numeric.ok_16_070_a1
private theorem mean16_071 : tested data16 dataPacked16 false 71 = true :=
  numericM071 Numeric.ok_16_071_a4 Numeric.ok_16_071_a3 Numeric.ok_16_071_a2 Numeric.ok_16_071_a1

theorem spanM16V064 : Segment data16 dataPacked16 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean16_064)
  (single mean16_065))
  (join 66 1 1
  (single mean16_066)
  (single mean16_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean16_068)
  (single mean16_069))
  (join 70 1 1
  (single mean16_070)
  (single mean16_071))))

private theorem mean16_080 : tested data16 dataPacked16 false 80 = true :=
  numericM080 Numeric.ok_16_080_a4 Numeric.ok_16_080_a3 Numeric.ok_16_080_a2 Numeric.ok_16_080_a1
private theorem mean16_081 : tested data16 dataPacked16 false 81 = true :=
  numericM081 Numeric.ok_16_081_a4 Numeric.ok_16_081_a3 Numeric.ok_16_081_a2 Numeric.ok_16_081_a1
private theorem mean16_082 : tested data16 dataPacked16 false 82 = true :=
  numericM082 Numeric.ok_16_082_a4 Numeric.ok_16_082_a3 Numeric.ok_16_082_a2 Numeric.ok_16_082_a1
private theorem mean16_083 : tested data16 dataPacked16 false 83 = true :=
  numericM083 Numeric.ok_16_083_a4 Numeric.ok_16_083_a3 Numeric.ok_16_083_a2 Numeric.ok_16_083_a1
private theorem mean16_084 : tested data16 dataPacked16 false 84 = true :=
  numericM084 Numeric.ok_16_084_a4 Numeric.ok_16_084_a3 Numeric.ok_16_084_a2 Numeric.ok_16_084_a1
private theorem mean16_085 : tested data16 dataPacked16 false 85 = true :=
  numericM085 Numeric.ok_16_085_a4 Numeric.ok_16_085_a3 Numeric.ok_16_085_a2 Numeric.ok_16_085_a1
private theorem mean16_086 : tested data16 dataPacked16 false 86 = true :=
  numericM086 Numeric.ok_16_086_a4 Numeric.ok_16_086_a3 Numeric.ok_16_086_a2 Numeric.ok_16_086_a1
private theorem mean16_087 : tested data16 dataPacked16 false 87 = true :=
  numericM087 Numeric.ok_16_087_a4 Numeric.ok_16_087_a3 Numeric.ok_16_087_a2 Numeric.ok_16_087_a1

theorem spanM16V080 : Segment data16 dataPacked16 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean16_080)
  (single mean16_081))
  (join 82 1 1
  (single mean16_082)
  (single mean16_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean16_084)
  (single mean16_085))
  (join 86 1 1
  (single mean16_086)
  (single mean16_087))))

private theorem mean16_088 : tested data16 dataPacked16 true 88 = true :=
  numericS088 Numeric.ok_16_088_a4 Numeric.ok_16_088_a5 Numeric.ok_16_088_a3 Numeric.ok_16_088_a2 Numeric.ok_16_088_a1
private theorem mean16_089 : tested data16 dataPacked16 true 89 = true :=
  numericS089 Numeric.ok_16_089_a4 Numeric.ok_16_089_a5 Numeric.ok_16_089_a3 Numeric.ok_16_089_a2 Numeric.ok_16_089_a1
private theorem mean16_090 : tested data16 dataPacked16 true 90 = true :=
  numericS090 Numeric.ok_16_090_a4 Numeric.ok_16_090_a5 Numeric.ok_16_090_a3 Numeric.ok_16_090_a2 Numeric.ok_16_090_a1
private theorem mean16_091 : tested data16 dataPacked16 true 91 = true :=
  numericS091 Numeric.ok_16_091_a4 Numeric.ok_16_091_a5 Numeric.ok_16_091_a3 Numeric.ok_16_091_a2 Numeric.ok_16_091_a1
private theorem mean16_092 : tested data16 dataPacked16 true 92 = true :=
  numericS092 Numeric.ok_16_092_a4 Numeric.ok_16_092_a5 Numeric.ok_16_092_a3 Numeric.ok_16_092_a2 Numeric.ok_16_092_a1
private theorem mean16_093 : tested data16 dataPacked16 true 93 = true :=
  numericS093 Numeric.ok_16_093_a4 Numeric.ok_16_093_a5 Numeric.ok_16_093_a3 Numeric.ok_16_093_a2 Numeric.ok_16_093_a1
private theorem mean16_094 : tested data16 dataPacked16 true 94 = true :=
  numericS094 Numeric.ok_16_094_a4 Numeric.ok_16_094_a5 Numeric.ok_16_094_a3 Numeric.ok_16_094_a2 Numeric.ok_16_094_a1
private theorem mean16_095 : tested data16 dataPacked16 true 95 = true :=
  numericS095 Numeric.ok_16_095_a4 Numeric.ok_16_095_a5 Numeric.ok_16_095_a3 Numeric.ok_16_095_a2 Numeric.ok_16_095_a1

theorem spanM16V088 : Segment data16 dataPacked16 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean16_088)
  (single mean16_089))
  (join 90 1 1
  (single mean16_090)
  (single mean16_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean16_092)
  (single mean16_093))
  (join 94 1 1
  (single mean16_094)
  (single mean16_095))))

private theorem mean16_096 : tested data16 dataPacked16 true 96 = true :=
  numericS096 Numeric.ok_16_096_a4 Numeric.ok_16_096_a5 Numeric.ok_16_096_a3 Numeric.ok_16_096_a2 Numeric.ok_16_096_a1
private theorem mean16_097 : tested data16 dataPacked16 true 97 = true :=
  numericS097 Numeric.ok_16_097_a4 Numeric.ok_16_097_a5 Numeric.ok_16_097_a3 Numeric.ok_16_097_a2 Numeric.ok_16_097_a1
private theorem mean16_098 : tested data16 dataPacked16 true 98 = true :=
  numericS098 Numeric.ok_16_098_a4 Numeric.ok_16_098_a5 Numeric.ok_16_098_a3 Numeric.ok_16_098_a2 Numeric.ok_16_098_a1
private theorem mean16_099 : tested data16 dataPacked16 true 99 = true :=
  numericS099 Numeric.ok_16_099_a4 Numeric.ok_16_099_a5 Numeric.ok_16_099_a3 Numeric.ok_16_099_a2 Numeric.ok_16_099_a1
private theorem mean16_100 : tested data16 dataPacked16 true 100 = true :=
  numericS100 Numeric.ok_16_100_a4 Numeric.ok_16_100_a5 Numeric.ok_16_100_a3 Numeric.ok_16_100_a2 Numeric.ok_16_100_b4 Numeric.ok_16_100_b3 Numeric.ok_16_100_b2
private theorem mean16_101 : tested data16 dataPacked16 true 101 = true :=
  numericS101 Numeric.ok_16_101_a4 Numeric.ok_16_101_a5 Numeric.ok_16_101_a3 Numeric.ok_16_101_a2 Numeric.ok_16_101_b4 Numeric.ok_16_101_b5 Numeric.ok_16_101_b3 Numeric.ok_16_101_b2
private theorem mean16_102 : tested data16 dataPacked16 true 102 = true :=
  numericS102 Numeric.ok_16_102_a4 Numeric.ok_16_102_a5 Numeric.ok_16_102_a3 Numeric.ok_16_102_a2 Numeric.ok_16_102_b4 Numeric.ok_16_102_b5 Numeric.ok_16_102_b3 Numeric.ok_16_102_b2
private theorem mean16_103 : tested data16 dataPacked16 true 103 = true :=
  numericS103 Numeric.ok_16_103_a4 Numeric.ok_16_103_a5 Numeric.ok_16_103_a3 Numeric.ok_16_103_a2 Numeric.ok_16_103_b4 Numeric.ok_16_103_b5 Numeric.ok_16_103_b3 Numeric.ok_16_103_b2

theorem spanM16V096 : Segment data16 dataPacked16 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean16_096)
  (single mean16_097))
  (join 98 1 1
  (single mean16_098)
  (single mean16_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean16_100)
  (single mean16_101))
  (join 102 1 1
  (single mean16_102)
  (single mean16_103))))

private theorem mean16_112 : tested data16 dataPacked16 false 112 = true :=
  numericM112 Numeric.ok_16_112_a4 Numeric.ok_16_112_a3 Numeric.ok_16_112_a2 Numeric.ok_16_112_b4 Numeric.ok_16_112_b3 Numeric.ok_16_112_b2
private theorem mean16_113 : tested data16 dataPacked16 false 113 = true :=
  numericM113 Numeric.ok_16_113_a4 Numeric.ok_16_113_a3 Numeric.ok_16_113_a2 Numeric.ok_16_113_b4 Numeric.ok_16_113_b3 Numeric.ok_16_113_b2
private theorem mean16_114 : tested data16 dataPacked16 false 114 = true :=
  numericM114 Numeric.ok_16_114_a4 Numeric.ok_16_114_a3 Numeric.ok_16_114_a2 Numeric.ok_16_114_b4 Numeric.ok_16_114_b3 Numeric.ok_16_114_b2
private theorem mean16_115 : tested data16 dataPacked16 false 115 = true :=
  numericM115 Numeric.ok_16_115_a4 Numeric.ok_16_115_a3 Numeric.ok_16_115_a2 Numeric.ok_16_115_b4 Numeric.ok_16_115_b3 Numeric.ok_16_115_b2
private theorem mean16_116 : tested data16 dataPacked16 false 116 = true :=
  numericM116 Numeric.ok_16_116_a4 Numeric.ok_16_116_a3 Numeric.ok_16_116_a2 Numeric.ok_16_116_b4 Numeric.ok_16_116_b3 Numeric.ok_16_116_b2
private theorem mean16_117 : tested data16 dataPacked16 false 117 = true :=
  numericM117 Numeric.ok_16_117_a4 Numeric.ok_16_117_a3 Numeric.ok_16_117_a2 Numeric.ok_16_117_b4 Numeric.ok_16_117_b3 Numeric.ok_16_117_b2
private theorem mean16_118 : tested data16 dataPacked16 false 118 = true :=
  numericM118 Numeric.ok_16_118_a4 Numeric.ok_16_118_a3 Numeric.ok_16_118_a2 Numeric.ok_16_118_b4 Numeric.ok_16_118_b3 Numeric.ok_16_118_b2
private theorem mean16_119 : tested data16 dataPacked16 false 119 = true :=
  numericM119 Numeric.ok_16_119_a4 Numeric.ok_16_119_a3 Numeric.ok_16_119_a2 Numeric.ok_16_119_b4 Numeric.ok_16_119_b3 Numeric.ok_16_119_b2

theorem spanM16V112 : Segment data16 dataPacked16 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean16_112)
  (single mean16_113))
  (join 114 1 1
  (single mean16_114)
  (single mean16_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean16_116)
  (single mean16_117))
  (join 118 1 1
  (single mean16_118)
  (single mean16_119))))

private theorem mean16_120 : tested data16 dataPacked16 false 120 = true :=
  numericM120 Numeric.ok_16_120_a4 Numeric.ok_16_120_a3 Numeric.ok_16_120_a2 Numeric.ok_16_120_b4 Numeric.ok_16_120_b3 Numeric.ok_16_120_b2
private theorem mean16_121 : tested data16 dataPacked16 false 121 = true :=
  numericM121 Numeric.ok_16_121_a4 Numeric.ok_16_121_a3 Numeric.ok_16_121_a2 Numeric.ok_16_121_b4 Numeric.ok_16_121_b3 Numeric.ok_16_121_b2
private theorem mean16_122 : tested data16 dataPacked16 false 122 = true :=
  numericM122 Numeric.ok_16_122_a4 Numeric.ok_16_122_a3 Numeric.ok_16_122_a2 Numeric.ok_16_122_b4 Numeric.ok_16_122_b3 Numeric.ok_16_122_b2
private theorem mean16_123 : tested data16 dataPacked16 false 123 = true :=
  numericM123 Numeric.ok_16_123_a4 Numeric.ok_16_123_a3 Numeric.ok_16_123_a2 Numeric.ok_16_123_b4 Numeric.ok_16_123_b3 Numeric.ok_16_123_b2
private theorem mean16_124 : tested data16 dataPacked16 false 124 = true :=
  numericM124 Numeric.ok_16_124_a4 Numeric.ok_16_124_a3 Numeric.ok_16_124_a2 Numeric.ok_16_124_b4 Numeric.ok_16_124_b3 Numeric.ok_16_124_b2
private theorem mean16_125 : tested data16 dataPacked16 false 125 = true :=
  numericM125 Numeric.ok_16_125_a4 Numeric.ok_16_125_a3 Numeric.ok_16_125_a2 Numeric.ok_16_125_b4 Numeric.ok_16_125_b3 Numeric.ok_16_125_b2
private theorem mean16_126 : tested data16 dataPacked16 false 126 = true :=
  numericM126 Numeric.ok_16_126_a4 Numeric.ok_16_126_a3 Numeric.ok_16_126_a2 Numeric.ok_16_126_b4 Numeric.ok_16_126_b3 Numeric.ok_16_126_b2
private theorem mean16_127 : tested data16 dataPacked16 false 127 = true :=
  numericM127 Numeric.ok_16_127_a4 Numeric.ok_16_127_a3 Numeric.ok_16_127_a2 Numeric.ok_16_127_b4 Numeric.ok_16_127_b3 Numeric.ok_16_127_b2

theorem spanM16V120 : Segment data16 dataPacked16 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean16_120)
  (single mean16_121))
  (join 122 1 1
  (single mean16_122)
  (single mean16_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean16_124)
  (single mean16_125))
  (join 126 1 1
  (single mean16_126)
  (single mean16_127))))

private theorem mean16_128 : tested data16 dataPacked16 false 128 = true :=
  numericM128 Numeric.ok_16_128_a4 Numeric.ok_16_128_a3 Numeric.ok_16_128_a2 Numeric.ok_16_128_b4 Numeric.ok_16_128_b3 Numeric.ok_16_128_b2
private theorem mean16_129 : tested data16 dataPacked16 false 129 = true :=
  numericM129 Numeric.ok_16_129_a4 Numeric.ok_16_129_a3 Numeric.ok_16_129_a2 Numeric.ok_16_129_b4 Numeric.ok_16_129_b3 Numeric.ok_16_129_b2
private theorem mean16_130 : tested data16 dataPacked16 false 130 = true :=
  numericM130 Numeric.ok_16_130_a4 Numeric.ok_16_130_a3 Numeric.ok_16_130_a2 Numeric.ok_16_130_b4 Numeric.ok_16_130_b3 Numeric.ok_16_130_b2
private theorem mean16_131 : tested data16 dataPacked16 false 131 = true :=
  numericM131 Numeric.ok_16_131_a4 Numeric.ok_16_131_a3 Numeric.ok_16_131_a2 Numeric.ok_16_131_b4 Numeric.ok_16_131_b3 Numeric.ok_16_131_b2
private theorem mean16_132 : tested data16 dataPacked16 false 132 = true :=
  numericM132 Numeric.ok_16_132_a4 Numeric.ok_16_132_a3 Numeric.ok_16_132_a2 Numeric.ok_16_132_b4 Numeric.ok_16_132_b3 Numeric.ok_16_132_b2
private theorem mean16_133 : tested data16 dataPacked16 false 133 = true :=
  numericM133 Numeric.ok_16_133_a4 Numeric.ok_16_133_a3 Numeric.ok_16_133_a2 Numeric.ok_16_133_b4 Numeric.ok_16_133_b3 Numeric.ok_16_133_b2
private theorem mean16_134 : tested data16 dataPacked16 false 134 = true :=
  numericM134 Numeric.ok_16_134_a4 Numeric.ok_16_134_a3 Numeric.ok_16_134_a2 Numeric.ok_16_134_b4 Numeric.ok_16_134_b3 Numeric.ok_16_134_b2
private theorem mean16_135 : tested data16 dataPacked16 false 135 = true :=
  numericM135 Numeric.ok_16_135_a4 Numeric.ok_16_135_a3 Numeric.ok_16_135_a2 Numeric.ok_16_135_b4 Numeric.ok_16_135_b3 Numeric.ok_16_135_b2

theorem spanM16V128 : Segment data16 dataPacked16 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean16_128)
  (single mean16_129))
  (join 130 1 1
  (single mean16_130)
  (single mean16_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean16_132)
  (single mean16_133))
  (join 134 1 1
  (single mean16_134)
  (single mean16_135))))


end Reservations.Exterior.CertKernel.Mixed
