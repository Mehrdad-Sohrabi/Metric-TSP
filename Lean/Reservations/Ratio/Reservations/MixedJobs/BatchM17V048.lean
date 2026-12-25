import Reservations.MixVerify17
import Reservations.TestM000
import Reservations.TestM080
import Reservations.TestS080
import Reservations.NumericMix.M17V048
import Reservations.NumericMix.M17V056
import Reservations.NumericMix.M17V064
import Reservations.NumericMix.M17V088
import Reservations.NumericMix.M17V096
import Reservations.NumericMix.M17V104
import Reservations.NumericMix.M17V120
import Reservations.NumericMix.M17V128

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean17_048 : tested data17 dataPacked17 false 48 = true :=
  numericM048 Numeric.ok_17_048_a4 Numeric.ok_17_048_a3 Numeric.ok_17_048_a2 Numeric.ok_17_048_a1
private theorem mean17_049 : tested data17 dataPacked17 false 49 = true :=
  numericM049 Numeric.ok_17_049_a4 Numeric.ok_17_049_a3 Numeric.ok_17_049_a2 Numeric.ok_17_049_a1
private theorem mean17_050 : tested data17 dataPacked17 false 50 = true :=
  numericM050 Numeric.ok_17_050_a4 Numeric.ok_17_050_a3 Numeric.ok_17_050_a2 Numeric.ok_17_050_a1
private theorem mean17_051 : tested data17 dataPacked17 false 51 = true :=
  numericM051 Numeric.ok_17_051_a4 Numeric.ok_17_051_a3 Numeric.ok_17_051_a2 Numeric.ok_17_051_a1
private theorem mean17_052 : tested data17 dataPacked17 false 52 = true :=
  numericM052 Numeric.ok_17_052_a4 Numeric.ok_17_052_a3 Numeric.ok_17_052_a2 Numeric.ok_17_052_a1
private theorem mean17_053 : tested data17 dataPacked17 false 53 = true :=
  numericM053 Numeric.ok_17_053_a4 Numeric.ok_17_053_a3 Numeric.ok_17_053_a2 Numeric.ok_17_053_a1
private theorem mean17_054 : tested data17 dataPacked17 false 54 = true :=
  numericM054 Numeric.ok_17_054_a4 Numeric.ok_17_054_a3 Numeric.ok_17_054_a2 Numeric.ok_17_054_a1
private theorem mean17_055 : tested data17 dataPacked17 false 55 = true :=
  numericM055 Numeric.ok_17_055_a4 Numeric.ok_17_055_a3 Numeric.ok_17_055_a2 Numeric.ok_17_055_a1

theorem spanM17V048 : Segment data17 dataPacked17 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean17_048)
  (single mean17_049))
  (join 50 1 1
  (single mean17_050)
  (single mean17_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean17_052)
  (single mean17_053))
  (join 54 1 1
  (single mean17_054)
  (single mean17_055))))

private theorem mean17_056 : tested data17 dataPacked17 false 56 = true :=
  numericM056 Numeric.ok_17_056_a4 Numeric.ok_17_056_a3 Numeric.ok_17_056_a2 Numeric.ok_17_056_a1
private theorem mean17_057 : tested data17 dataPacked17 false 57 = true :=
  numericM057 Numeric.ok_17_057_a4 Numeric.ok_17_057_a3 Numeric.ok_17_057_a2 Numeric.ok_17_057_a1
private theorem mean17_058 : tested data17 dataPacked17 false 58 = true :=
  numericM058 Numeric.ok_17_058_a4 Numeric.ok_17_058_a3 Numeric.ok_17_058_a2 Numeric.ok_17_058_a1
private theorem mean17_059 : tested data17 dataPacked17 false 59 = true :=
  numericM059 Numeric.ok_17_059_a4 Numeric.ok_17_059_a3 Numeric.ok_17_059_a2 Numeric.ok_17_059_a1
private theorem mean17_060 : tested data17 dataPacked17 false 60 = true :=
  numericM060 Numeric.ok_17_060_a4 Numeric.ok_17_060_a3 Numeric.ok_17_060_a2 Numeric.ok_17_060_a1
private theorem mean17_061 : tested data17 dataPacked17 false 61 = true :=
  numericM061 Numeric.ok_17_061_a4 Numeric.ok_17_061_a3 Numeric.ok_17_061_a2 Numeric.ok_17_061_a1
private theorem mean17_062 : tested data17 dataPacked17 false 62 = true :=
  numericM062 Numeric.ok_17_062_a4 Numeric.ok_17_062_a3 Numeric.ok_17_062_a2 Numeric.ok_17_062_a1
private theorem mean17_063 : tested data17 dataPacked17 false 63 = true :=
  numericM063 Numeric.ok_17_063_a4 Numeric.ok_17_063_a3 Numeric.ok_17_063_a2 Numeric.ok_17_063_a1

theorem spanM17V056 : Segment data17 dataPacked17 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean17_056)
  (single mean17_057))
  (join 58 1 1
  (single mean17_058)
  (single mean17_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean17_060)
  (single mean17_061))
  (join 62 1 1
  (single mean17_062)
  (single mean17_063))))

private theorem mean17_064 : tested data17 dataPacked17 false 64 = true :=
  numericM064 Numeric.ok_17_064_a4 Numeric.ok_17_064_a3 Numeric.ok_17_064_a2 Numeric.ok_17_064_a1
private theorem mean17_065 : tested data17 dataPacked17 false 65 = true :=
  numericM065 Numeric.ok_17_065_a4 Numeric.ok_17_065_a3 Numeric.ok_17_065_a2 Numeric.ok_17_065_a1
private theorem mean17_066 : tested data17 dataPacked17 false 66 = true :=
  numericM066 Numeric.ok_17_066_a4 Numeric.ok_17_066_a3 Numeric.ok_17_066_a2 Numeric.ok_17_066_a1
private theorem mean17_067 : tested data17 dataPacked17 false 67 = true :=
  numericM067 Numeric.ok_17_067_a4 Numeric.ok_17_067_a3 Numeric.ok_17_067_a2 Numeric.ok_17_067_a1
private theorem mean17_068 : tested data17 dataPacked17 false 68 = true :=
  numericM068 Numeric.ok_17_068_a4 Numeric.ok_17_068_a3 Numeric.ok_17_068_a2 Numeric.ok_17_068_a1
private theorem mean17_069 : tested data17 dataPacked17 false 69 = true :=
  numericM069 Numeric.ok_17_069_a4 Numeric.ok_17_069_a3 Numeric.ok_17_069_a2 Numeric.ok_17_069_a1
private theorem mean17_070 : tested data17 dataPacked17 false 70 = true :=
  numericM070 Numeric.ok_17_070_a4 Numeric.ok_17_070_a3 Numeric.ok_17_070_a2 Numeric.ok_17_070_a1
private theorem mean17_071 : tested data17 dataPacked17 false 71 = true :=
  numericM071 Numeric.ok_17_071_a4 Numeric.ok_17_071_a3 Numeric.ok_17_071_a2 Numeric.ok_17_071_a1

theorem spanM17V064 : Segment data17 dataPacked17 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean17_064)
  (single mean17_065))
  (join 66 1 1
  (single mean17_066)
  (single mean17_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean17_068)
  (single mean17_069))
  (join 70 1 1
  (single mean17_070)
  (single mean17_071))))

private theorem mean17_088 : tested data17 dataPacked17 true 88 = true :=
  numericS088 Numeric.ok_17_088_a4 Numeric.ok_17_088_a5 Numeric.ok_17_088_a3 Numeric.ok_17_088_a2 Numeric.ok_17_088_a1
private theorem mean17_089 : tested data17 dataPacked17 true 89 = true :=
  numericS089 Numeric.ok_17_089_a4 Numeric.ok_17_089_a5 Numeric.ok_17_089_a3 Numeric.ok_17_089_a2 Numeric.ok_17_089_a1
private theorem mean17_090 : tested data17 dataPacked17 true 90 = true :=
  numericS090 Numeric.ok_17_090_a4 Numeric.ok_17_090_a5 Numeric.ok_17_090_a3 Numeric.ok_17_090_a2 Numeric.ok_17_090_a1
private theorem mean17_091 : tested data17 dataPacked17 true 91 = true :=
  numericS091 Numeric.ok_17_091_a4 Numeric.ok_17_091_a5 Numeric.ok_17_091_a3 Numeric.ok_17_091_a2 Numeric.ok_17_091_a1
private theorem mean17_092 : tested data17 dataPacked17 true 92 = true :=
  numericS092 Numeric.ok_17_092_a4 Numeric.ok_17_092_a5 Numeric.ok_17_092_a3 Numeric.ok_17_092_a2 Numeric.ok_17_092_a1
private theorem mean17_093 : tested data17 dataPacked17 true 93 = true :=
  numericS093 Numeric.ok_17_093_a4 Numeric.ok_17_093_a5 Numeric.ok_17_093_a3 Numeric.ok_17_093_a2 Numeric.ok_17_093_a1
private theorem mean17_094 : tested data17 dataPacked17 true 94 = true :=
  numericS094 Numeric.ok_17_094_a4 Numeric.ok_17_094_a5 Numeric.ok_17_094_a3 Numeric.ok_17_094_a2 Numeric.ok_17_094_a1
private theorem mean17_095 : tested data17 dataPacked17 true 95 = true :=
  numericS095 Numeric.ok_17_095_a4 Numeric.ok_17_095_a5 Numeric.ok_17_095_a3 Numeric.ok_17_095_a2 Numeric.ok_17_095_a1

theorem spanM17V088 : Segment data17 dataPacked17 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean17_088)
  (single mean17_089))
  (join 90 1 1
  (single mean17_090)
  (single mean17_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean17_092)
  (single mean17_093))
  (join 94 1 1
  (single mean17_094)
  (single mean17_095))))

private theorem mean17_096 : tested data17 dataPacked17 true 96 = true :=
  numericS096 Numeric.ok_17_096_a4 Numeric.ok_17_096_a5 Numeric.ok_17_096_a3 Numeric.ok_17_096_a2 Numeric.ok_17_096_a1
private theorem mean17_097 : tested data17 dataPacked17 true 97 = true :=
  numericS097 Numeric.ok_17_097_a4 Numeric.ok_17_097_a5 Numeric.ok_17_097_a3 Numeric.ok_17_097_a2 Numeric.ok_17_097_a1
private theorem mean17_098 : tested data17 dataPacked17 true 98 = true :=
  numericS098 Numeric.ok_17_098_a4 Numeric.ok_17_098_a5 Numeric.ok_17_098_a3 Numeric.ok_17_098_a2 Numeric.ok_17_098_a1
private theorem mean17_099 : tested data17 dataPacked17 true 99 = true :=
  numericS099 Numeric.ok_17_099_a4 Numeric.ok_17_099_a5 Numeric.ok_17_099_a3 Numeric.ok_17_099_a2 Numeric.ok_17_099_a1
private theorem mean17_100 : tested data17 dataPacked17 true 100 = true :=
  numericS100 Numeric.ok_17_100_a4 Numeric.ok_17_100_a5 Numeric.ok_17_100_a3 Numeric.ok_17_100_a2 Numeric.ok_17_100_b4 Numeric.ok_17_100_b3 Numeric.ok_17_100_b2
private theorem mean17_101 : tested data17 dataPacked17 true 101 = true :=
  numericS101 Numeric.ok_17_101_a4 Numeric.ok_17_101_a5 Numeric.ok_17_101_a3 Numeric.ok_17_101_a2 Numeric.ok_17_101_b4 Numeric.ok_17_101_b5 Numeric.ok_17_101_b3 Numeric.ok_17_101_b2
private theorem mean17_102 : tested data17 dataPacked17 true 102 = true :=
  numericS102 Numeric.ok_17_102_a4 Numeric.ok_17_102_a5 Numeric.ok_17_102_a3 Numeric.ok_17_102_a2 Numeric.ok_17_102_b4 Numeric.ok_17_102_b5 Numeric.ok_17_102_b3 Numeric.ok_17_102_b2
private theorem mean17_103 : tested data17 dataPacked17 true 103 = true :=
  numericS103 Numeric.ok_17_103_a4 Numeric.ok_17_103_a5 Numeric.ok_17_103_a3 Numeric.ok_17_103_a2 Numeric.ok_17_103_b4 Numeric.ok_17_103_b5 Numeric.ok_17_103_b3 Numeric.ok_17_103_b2

theorem spanM17V096 : Segment data17 dataPacked17 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean17_096)
  (single mean17_097))
  (join 98 1 1
  (single mean17_098)
  (single mean17_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean17_100)
  (single mean17_101))
  (join 102 1 1
  (single mean17_102)
  (single mean17_103))))

private theorem mean17_104 : tested data17 dataPacked17 false 104 = true :=
  numericM104 Numeric.ok_17_104_a4 Numeric.ok_17_104_a3 Numeric.ok_17_104_a2 Numeric.ok_17_104_b4 Numeric.ok_17_104_b3 Numeric.ok_17_104_b2
private theorem mean17_105 : tested data17 dataPacked17 false 105 = true :=
  numericM105 Numeric.ok_17_105_a4 Numeric.ok_17_105_a3 Numeric.ok_17_105_a2 Numeric.ok_17_105_b4 Numeric.ok_17_105_b3 Numeric.ok_17_105_b2
private theorem mean17_106 : tested data17 dataPacked17 false 106 = true :=
  numericM106 Numeric.ok_17_106_a4 Numeric.ok_17_106_a3 Numeric.ok_17_106_a2 Numeric.ok_17_106_b4 Numeric.ok_17_106_b3 Numeric.ok_17_106_b2
private theorem mean17_107 : tested data17 dataPacked17 false 107 = true :=
  numericM107 Numeric.ok_17_107_a4 Numeric.ok_17_107_a3 Numeric.ok_17_107_a2 Numeric.ok_17_107_b4 Numeric.ok_17_107_b3 Numeric.ok_17_107_b2
private theorem mean17_108 : tested data17 dataPacked17 false 108 = true :=
  numericM108 Numeric.ok_17_108_a4 Numeric.ok_17_108_a3 Numeric.ok_17_108_a2 Numeric.ok_17_108_b4 Numeric.ok_17_108_b3 Numeric.ok_17_108_b2
private theorem mean17_109 : tested data17 dataPacked17 false 109 = true :=
  numericM109 Numeric.ok_17_109_a4 Numeric.ok_17_109_a3 Numeric.ok_17_109_a2 Numeric.ok_17_109_b4 Numeric.ok_17_109_b3 Numeric.ok_17_109_b2
private theorem mean17_110 : tested data17 dataPacked17 false 110 = true :=
  numericM110 Numeric.ok_17_110_a4 Numeric.ok_17_110_a3 Numeric.ok_17_110_a2 Numeric.ok_17_110_b4 Numeric.ok_17_110_b3 Numeric.ok_17_110_b2
private theorem mean17_111 : tested data17 dataPacked17 false 111 = true :=
  numericM111 Numeric.ok_17_111_a4 Numeric.ok_17_111_a3 Numeric.ok_17_111_a2 Numeric.ok_17_111_b4 Numeric.ok_17_111_b3 Numeric.ok_17_111_b2

theorem spanM17V104 : Segment data17 dataPacked17 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean17_104)
  (single mean17_105))
  (join 106 1 1
  (single mean17_106)
  (single mean17_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean17_108)
  (single mean17_109))
  (join 110 1 1
  (single mean17_110)
  (single mean17_111))))

private theorem mean17_120 : tested data17 dataPacked17 false 120 = true :=
  numericM120 Numeric.ok_17_120_a4 Numeric.ok_17_120_a3 Numeric.ok_17_120_a2 Numeric.ok_17_120_b4 Numeric.ok_17_120_b3 Numeric.ok_17_120_b2
private theorem mean17_121 : tested data17 dataPacked17 false 121 = true :=
  numericM121 Numeric.ok_17_121_a4 Numeric.ok_17_121_a3 Numeric.ok_17_121_a2 Numeric.ok_17_121_b4 Numeric.ok_17_121_b3 Numeric.ok_17_121_b2
private theorem mean17_122 : tested data17 dataPacked17 false 122 = true :=
  numericM122 Numeric.ok_17_122_a4 Numeric.ok_17_122_a3 Numeric.ok_17_122_a2 Numeric.ok_17_122_b4 Numeric.ok_17_122_b3 Numeric.ok_17_122_b2
private theorem mean17_123 : tested data17 dataPacked17 false 123 = true :=
  numericM123 Numeric.ok_17_123_a4 Numeric.ok_17_123_a3 Numeric.ok_17_123_a2 Numeric.ok_17_123_b4 Numeric.ok_17_123_b3 Numeric.ok_17_123_b2
private theorem mean17_124 : tested data17 dataPacked17 false 124 = true :=
  numericM124 Numeric.ok_17_124_a4 Numeric.ok_17_124_a3 Numeric.ok_17_124_a2 Numeric.ok_17_124_b4 Numeric.ok_17_124_b3 Numeric.ok_17_124_b2
private theorem mean17_125 : tested data17 dataPacked17 false 125 = true :=
  numericM125 Numeric.ok_17_125_a4 Numeric.ok_17_125_a3 Numeric.ok_17_125_a2 Numeric.ok_17_125_b4 Numeric.ok_17_125_b3 Numeric.ok_17_125_b2
private theorem mean17_126 : tested data17 dataPacked17 false 126 = true :=
  numericM126 Numeric.ok_17_126_a4 Numeric.ok_17_126_a3 Numeric.ok_17_126_a2 Numeric.ok_17_126_b4 Numeric.ok_17_126_b3 Numeric.ok_17_126_b2
private theorem mean17_127 : tested data17 dataPacked17 false 127 = true :=
  numericM127 Numeric.ok_17_127_a4 Numeric.ok_17_127_a3 Numeric.ok_17_127_a2 Numeric.ok_17_127_b4 Numeric.ok_17_127_b3 Numeric.ok_17_127_b2

theorem spanM17V120 : Segment data17 dataPacked17 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean17_120)
  (single mean17_121))
  (join 122 1 1
  (single mean17_122)
  (single mean17_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean17_124)
  (single mean17_125))
  (join 126 1 1
  (single mean17_126)
  (single mean17_127))))

private theorem mean17_128 : tested data17 dataPacked17 false 128 = true :=
  numericM128 Numeric.ok_17_128_a4 Numeric.ok_17_128_a3 Numeric.ok_17_128_a2 Numeric.ok_17_128_b4 Numeric.ok_17_128_b3 Numeric.ok_17_128_b2
private theorem mean17_129 : tested data17 dataPacked17 false 129 = true :=
  numericM129 Numeric.ok_17_129_a4 Numeric.ok_17_129_a3 Numeric.ok_17_129_a2 Numeric.ok_17_129_b4 Numeric.ok_17_129_b3 Numeric.ok_17_129_b2
private theorem mean17_130 : tested data17 dataPacked17 false 130 = true :=
  numericM130 Numeric.ok_17_130_a4 Numeric.ok_17_130_a3 Numeric.ok_17_130_a2 Numeric.ok_17_130_b4 Numeric.ok_17_130_b3 Numeric.ok_17_130_b2
private theorem mean17_131 : tested data17 dataPacked17 false 131 = true :=
  numericM131 Numeric.ok_17_131_a4 Numeric.ok_17_131_a3 Numeric.ok_17_131_a2 Numeric.ok_17_131_b4 Numeric.ok_17_131_b3 Numeric.ok_17_131_b2
private theorem mean17_132 : tested data17 dataPacked17 false 132 = true :=
  numericM132 Numeric.ok_17_132_a4 Numeric.ok_17_132_a3 Numeric.ok_17_132_a2 Numeric.ok_17_132_b4 Numeric.ok_17_132_b3 Numeric.ok_17_132_b2
private theorem mean17_133 : tested data17 dataPacked17 false 133 = true :=
  numericM133 Numeric.ok_17_133_a4 Numeric.ok_17_133_a3 Numeric.ok_17_133_a2 Numeric.ok_17_133_b4 Numeric.ok_17_133_b3 Numeric.ok_17_133_b2
private theorem mean17_134 : tested data17 dataPacked17 false 134 = true :=
  numericM134 Numeric.ok_17_134_a4 Numeric.ok_17_134_a3 Numeric.ok_17_134_a2 Numeric.ok_17_134_b4 Numeric.ok_17_134_b3 Numeric.ok_17_134_b2
private theorem mean17_135 : tested data17 dataPacked17 false 135 = true :=
  numericM135 Numeric.ok_17_135_a4 Numeric.ok_17_135_a3 Numeric.ok_17_135_a2 Numeric.ok_17_135_b4 Numeric.ok_17_135_b3 Numeric.ok_17_135_b2

theorem spanM17V128 : Segment data17 dataPacked17 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean17_128)
  (single mean17_129))
  (join 130 1 1
  (single mean17_130)
  (single mean17_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean17_132)
  (single mean17_133))
  (join 134 1 1
  (single mean17_134)
  (single mean17_135))))


end Reservations.Exterior.CertKernel.Mixed
