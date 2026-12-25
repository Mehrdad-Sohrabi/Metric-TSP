import Reservations.MixVerify20
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M20V064
import Reservations.NumericMix.M20V072
import Reservations.NumericMix.M20V080
import Reservations.NumericMix.M20V088
import Reservations.NumericMix.M20V096
import Reservations.NumericMix.M20V104
import Reservations.NumericMix.M20V112
import Reservations.NumericMix.M20V120
import Reservations.NumericMix.M20V128

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean20_064 : tested data20 dataPacked20 false 64 = true :=
  numericM064 Numeric.ok_20_064_a4 Numeric.ok_20_064_a3 Numeric.ok_20_064_a2 Numeric.ok_20_064_a1
private theorem mean20_065 : tested data20 dataPacked20 false 65 = true :=
  numericM065 Numeric.ok_20_065_a4 Numeric.ok_20_065_a3 Numeric.ok_20_065_a2 Numeric.ok_20_065_a1
private theorem mean20_066 : tested data20 dataPacked20 false 66 = true :=
  numericM066 Numeric.ok_20_066_a4 Numeric.ok_20_066_a3 Numeric.ok_20_066_a2 Numeric.ok_20_066_a1
private theorem mean20_067 : tested data20 dataPacked20 false 67 = true :=
  numericM067 Numeric.ok_20_067_a4 Numeric.ok_20_067_a3 Numeric.ok_20_067_a2 Numeric.ok_20_067_a1
private theorem mean20_068 : tested data20 dataPacked20 false 68 = true :=
  numericM068 Numeric.ok_20_068_a4 Numeric.ok_20_068_a3 Numeric.ok_20_068_a2 Numeric.ok_20_068_a1
private theorem mean20_069 : tested data20 dataPacked20 false 69 = true :=
  numericM069 Numeric.ok_20_069_a4 Numeric.ok_20_069_a3 Numeric.ok_20_069_a2 Numeric.ok_20_069_a1
private theorem mean20_070 : tested data20 dataPacked20 false 70 = true :=
  numericM070 Numeric.ok_20_070_a4 Numeric.ok_20_070_a3 Numeric.ok_20_070_a2 Numeric.ok_20_070_a1
private theorem mean20_071 : tested data20 dataPacked20 false 71 = true :=
  numericM071 Numeric.ok_20_071_a4 Numeric.ok_20_071_a3 Numeric.ok_20_071_a2 Numeric.ok_20_071_a1

theorem spanM20V064 : Segment data20 dataPacked20 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean20_064)
  (single mean20_065))
  (join 66 1 1
  (single mean20_066)
  (single mean20_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean20_068)
  (single mean20_069))
  (join 70 1 1
  (single mean20_070)
  (single mean20_071))))

private theorem mean20_072 : tested data20 dataPacked20 false 72 = true :=
  numericM072 Numeric.ok_20_072_a4 Numeric.ok_20_072_a3 Numeric.ok_20_072_a2 Numeric.ok_20_072_a1
private theorem mean20_073 : tested data20 dataPacked20 false 73 = true :=
  numericM073 Numeric.ok_20_073_a4 Numeric.ok_20_073_a3 Numeric.ok_20_073_a2 Numeric.ok_20_073_a1
private theorem mean20_074 : tested data20 dataPacked20 false 74 = true :=
  numericM074 Numeric.ok_20_074_a4 Numeric.ok_20_074_a3 Numeric.ok_20_074_a2 Numeric.ok_20_074_a1
private theorem mean20_075 : tested data20 dataPacked20 false 75 = true :=
  numericM075 Numeric.ok_20_075_a4 Numeric.ok_20_075_a3 Numeric.ok_20_075_a2 Numeric.ok_20_075_a1
private theorem mean20_076 : tested data20 dataPacked20 false 76 = true :=
  numericM076 Numeric.ok_20_076_a4 Numeric.ok_20_076_a3 Numeric.ok_20_076_a2 Numeric.ok_20_076_a1
private theorem mean20_077 : tested data20 dataPacked20 false 77 = true :=
  numericM077 Numeric.ok_20_077_a4 Numeric.ok_20_077_a3 Numeric.ok_20_077_a2 Numeric.ok_20_077_a1
private theorem mean20_078 : tested data20 dataPacked20 false 78 = true :=
  numericM078 Numeric.ok_20_078_a4 Numeric.ok_20_078_a3 Numeric.ok_20_078_a2 Numeric.ok_20_078_a1
private theorem mean20_079 : tested data20 dataPacked20 false 79 = true :=
  numericM079 Numeric.ok_20_079_a4 Numeric.ok_20_079_a3 Numeric.ok_20_079_a2 Numeric.ok_20_079_a1

theorem spanM20V072 : Segment data20 dataPacked20 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean20_072)
  (single mean20_073))
  (join 74 1 1
  (single mean20_074)
  (single mean20_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean20_076)
  (single mean20_077))
  (join 78 1 1
  (single mean20_078)
  (single mean20_079))))

private theorem mean20_080 : tested data20 dataPacked20 false 80 = true :=
  numericM080 Numeric.ok_20_080_a4 Numeric.ok_20_080_a3 Numeric.ok_20_080_a2 Numeric.ok_20_080_a1
private theorem mean20_081 : tested data20 dataPacked20 false 81 = true :=
  numericM081 Numeric.ok_20_081_a4 Numeric.ok_20_081_a3 Numeric.ok_20_081_a2 Numeric.ok_20_081_a1
private theorem mean20_082 : tested data20 dataPacked20 false 82 = true :=
  numericM082 Numeric.ok_20_082_a4 Numeric.ok_20_082_a3 Numeric.ok_20_082_a2 Numeric.ok_20_082_a1
private theorem mean20_083 : tested data20 dataPacked20 false 83 = true :=
  numericM083 Numeric.ok_20_083_a4 Numeric.ok_20_083_a3 Numeric.ok_20_083_a2 Numeric.ok_20_083_a1
private theorem mean20_084 : tested data20 dataPacked20 false 84 = true :=
  numericM084 Numeric.ok_20_084_a4 Numeric.ok_20_084_a3 Numeric.ok_20_084_a2 Numeric.ok_20_084_a1
private theorem mean20_085 : tested data20 dataPacked20 false 85 = true :=
  numericM085 Numeric.ok_20_085_a4 Numeric.ok_20_085_a3 Numeric.ok_20_085_a2 Numeric.ok_20_085_a1
private theorem mean20_086 : tested data20 dataPacked20 false 86 = true :=
  numericM086 Numeric.ok_20_086_a4 Numeric.ok_20_086_a3 Numeric.ok_20_086_a2 Numeric.ok_20_086_a1
private theorem mean20_087 : tested data20 dataPacked20 false 87 = true :=
  numericM087 Numeric.ok_20_087_a4 Numeric.ok_20_087_a3 Numeric.ok_20_087_a2 Numeric.ok_20_087_a1

theorem spanM20V080 : Segment data20 dataPacked20 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean20_080)
  (single mean20_081))
  (join 82 1 1
  (single mean20_082)
  (single mean20_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean20_084)
  (single mean20_085))
  (join 86 1 1
  (single mean20_086)
  (single mean20_087))))

private theorem mean20_088 : tested data20 dataPacked20 false 88 = true :=
  numericM088 Numeric.ok_20_088_a4 Numeric.ok_20_088_a3 Numeric.ok_20_088_a2 Numeric.ok_20_088_a1
private theorem mean20_089 : tested data20 dataPacked20 false 89 = true :=
  numericM089 Numeric.ok_20_089_a4 Numeric.ok_20_089_a3 Numeric.ok_20_089_a2 Numeric.ok_20_089_a1
private theorem mean20_090 : tested data20 dataPacked20 false 90 = true :=
  numericM090 Numeric.ok_20_090_a4 Numeric.ok_20_090_a3 Numeric.ok_20_090_a2 Numeric.ok_20_090_a1
private theorem mean20_091 : tested data20 dataPacked20 false 91 = true :=
  numericM091 Numeric.ok_20_091_a4 Numeric.ok_20_091_a3 Numeric.ok_20_091_a2 Numeric.ok_20_091_a1
private theorem mean20_092 : tested data20 dataPacked20 false 92 = true :=
  numericM092 Numeric.ok_20_092_a4 Numeric.ok_20_092_a3 Numeric.ok_20_092_a2 Numeric.ok_20_092_a1
private theorem mean20_093 : tested data20 dataPacked20 false 93 = true :=
  numericM093 Numeric.ok_20_093_a4 Numeric.ok_20_093_a3 Numeric.ok_20_093_a2 Numeric.ok_20_093_a1
private theorem mean20_094 : tested data20 dataPacked20 false 94 = true :=
  numericM094 Numeric.ok_20_094_a4 Numeric.ok_20_094_a3 Numeric.ok_20_094_a2 Numeric.ok_20_094_a1
private theorem mean20_095 : tested data20 dataPacked20 false 95 = true :=
  numericM095 Numeric.ok_20_095_a4 Numeric.ok_20_095_a3 Numeric.ok_20_095_a2 Numeric.ok_20_095_a1

theorem spanM20V088 : Segment data20 dataPacked20 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean20_088)
  (single mean20_089))
  (join 90 1 1
  (single mean20_090)
  (single mean20_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean20_092)
  (single mean20_093))
  (join 94 1 1
  (single mean20_094)
  (single mean20_095))))

private theorem mean20_096 : tested data20 dataPacked20 false 96 = true :=
  numericM096 Numeric.ok_20_096_a4 Numeric.ok_20_096_a3 Numeric.ok_20_096_a2 Numeric.ok_20_096_a1
private theorem mean20_097 : tested data20 dataPacked20 false 97 = true :=
  numericM097 Numeric.ok_20_097_a4 Numeric.ok_20_097_a3 Numeric.ok_20_097_a2 Numeric.ok_20_097_a1
private theorem mean20_098 : tested data20 dataPacked20 false 98 = true :=
  numericM098 Numeric.ok_20_098_a4 Numeric.ok_20_098_a3 Numeric.ok_20_098_a2 Numeric.ok_20_098_a1
private theorem mean20_099 : tested data20 dataPacked20 false 99 = true :=
  numericM099 Numeric.ok_20_099_a4 Numeric.ok_20_099_a3 Numeric.ok_20_099_a2 Numeric.ok_20_099_a1
private theorem mean20_100 : tested data20 dataPacked20 false 100 = true :=
  numericM100 Numeric.ok_20_100_a4 Numeric.ok_20_100_a3 Numeric.ok_20_100_a2 Numeric.ok_20_100_b4 Numeric.ok_20_100_b3 Numeric.ok_20_100_b2
private theorem mean20_101 : tested data20 dataPacked20 false 101 = true :=
  numericM101 Numeric.ok_20_101_a4 Numeric.ok_20_101_a3 Numeric.ok_20_101_a2 Numeric.ok_20_101_b4 Numeric.ok_20_101_b3 Numeric.ok_20_101_b2
private theorem mean20_102 : tested data20 dataPacked20 false 102 = true :=
  numericM102 Numeric.ok_20_102_a4 Numeric.ok_20_102_a3 Numeric.ok_20_102_a2 Numeric.ok_20_102_b4 Numeric.ok_20_102_b3 Numeric.ok_20_102_b2
private theorem mean20_103 : tested data20 dataPacked20 false 103 = true :=
  numericM103 Numeric.ok_20_103_a4 Numeric.ok_20_103_a3 Numeric.ok_20_103_a2 Numeric.ok_20_103_b4 Numeric.ok_20_103_b3 Numeric.ok_20_103_b2

theorem spanM20V096 : Segment data20 dataPacked20 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean20_096)
  (single mean20_097))
  (join 98 1 1
  (single mean20_098)
  (single mean20_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean20_100)
  (single mean20_101))
  (join 102 1 1
  (single mean20_102)
  (single mean20_103))))

private theorem mean20_104 : tested data20 dataPacked20 false 104 = true :=
  numericM104 Numeric.ok_20_104_a4 Numeric.ok_20_104_a3 Numeric.ok_20_104_a2 Numeric.ok_20_104_b4 Numeric.ok_20_104_b3 Numeric.ok_20_104_b2
private theorem mean20_105 : tested data20 dataPacked20 false 105 = true :=
  numericM105 Numeric.ok_20_105_a4 Numeric.ok_20_105_a3 Numeric.ok_20_105_a2 Numeric.ok_20_105_b4 Numeric.ok_20_105_b3 Numeric.ok_20_105_b2
private theorem mean20_106 : tested data20 dataPacked20 false 106 = true :=
  numericM106 Numeric.ok_20_106_a4 Numeric.ok_20_106_a3 Numeric.ok_20_106_a2 Numeric.ok_20_106_b4 Numeric.ok_20_106_b3 Numeric.ok_20_106_b2
private theorem mean20_107 : tested data20 dataPacked20 false 107 = true :=
  numericM107 Numeric.ok_20_107_a4 Numeric.ok_20_107_a3 Numeric.ok_20_107_a2 Numeric.ok_20_107_b4 Numeric.ok_20_107_b3 Numeric.ok_20_107_b2
private theorem mean20_108 : tested data20 dataPacked20 false 108 = true :=
  numericM108 Numeric.ok_20_108_a4 Numeric.ok_20_108_a3 Numeric.ok_20_108_a2 Numeric.ok_20_108_b4 Numeric.ok_20_108_b3 Numeric.ok_20_108_b2
private theorem mean20_109 : tested data20 dataPacked20 false 109 = true :=
  numericM109 Numeric.ok_20_109_a4 Numeric.ok_20_109_a3 Numeric.ok_20_109_a2 Numeric.ok_20_109_b4 Numeric.ok_20_109_b3 Numeric.ok_20_109_b2
private theorem mean20_110 : tested data20 dataPacked20 false 110 = true :=
  numericM110 Numeric.ok_20_110_a4 Numeric.ok_20_110_a3 Numeric.ok_20_110_a2 Numeric.ok_20_110_b4 Numeric.ok_20_110_b3 Numeric.ok_20_110_b2
private theorem mean20_111 : tested data20 dataPacked20 false 111 = true :=
  numericM111 Numeric.ok_20_111_a4 Numeric.ok_20_111_a3 Numeric.ok_20_111_a2 Numeric.ok_20_111_b4 Numeric.ok_20_111_b3 Numeric.ok_20_111_b2

theorem spanM20V104 : Segment data20 dataPacked20 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean20_104)
  (single mean20_105))
  (join 106 1 1
  (single mean20_106)
  (single mean20_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean20_108)
  (single mean20_109))
  (join 110 1 1
  (single mean20_110)
  (single mean20_111))))

private theorem mean20_112 : tested data20 dataPacked20 false 112 = true :=
  numericM112 Numeric.ok_20_112_a4 Numeric.ok_20_112_a3 Numeric.ok_20_112_a2 Numeric.ok_20_112_b4 Numeric.ok_20_112_b3 Numeric.ok_20_112_b2
private theorem mean20_113 : tested data20 dataPacked20 false 113 = true :=
  numericM113 Numeric.ok_20_113_a4 Numeric.ok_20_113_a3 Numeric.ok_20_113_a2 Numeric.ok_20_113_b4 Numeric.ok_20_113_b3 Numeric.ok_20_113_b2
private theorem mean20_114 : tested data20 dataPacked20 false 114 = true :=
  numericM114 Numeric.ok_20_114_a4 Numeric.ok_20_114_a3 Numeric.ok_20_114_a2 Numeric.ok_20_114_b4 Numeric.ok_20_114_b3 Numeric.ok_20_114_b2
private theorem mean20_115 : tested data20 dataPacked20 false 115 = true :=
  numericM115 Numeric.ok_20_115_a4 Numeric.ok_20_115_a3 Numeric.ok_20_115_a2 Numeric.ok_20_115_b4 Numeric.ok_20_115_b3 Numeric.ok_20_115_b2
private theorem mean20_116 : tested data20 dataPacked20 false 116 = true :=
  numericM116 Numeric.ok_20_116_a4 Numeric.ok_20_116_a3 Numeric.ok_20_116_a2 Numeric.ok_20_116_b4 Numeric.ok_20_116_b3 Numeric.ok_20_116_b2
private theorem mean20_117 : tested data20 dataPacked20 false 117 = true :=
  numericM117 Numeric.ok_20_117_a4 Numeric.ok_20_117_a3 Numeric.ok_20_117_a2 Numeric.ok_20_117_b4 Numeric.ok_20_117_b3 Numeric.ok_20_117_b2
private theorem mean20_118 : tested data20 dataPacked20 false 118 = true :=
  numericM118 Numeric.ok_20_118_a4 Numeric.ok_20_118_a3 Numeric.ok_20_118_a2 Numeric.ok_20_118_b4 Numeric.ok_20_118_b3 Numeric.ok_20_118_b2
private theorem mean20_119 : tested data20 dataPacked20 false 119 = true :=
  numericM119 Numeric.ok_20_119_a4 Numeric.ok_20_119_a3 Numeric.ok_20_119_a2 Numeric.ok_20_119_b4 Numeric.ok_20_119_b3 Numeric.ok_20_119_b2

theorem spanM20V112 : Segment data20 dataPacked20 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean20_112)
  (single mean20_113))
  (join 114 1 1
  (single mean20_114)
  (single mean20_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean20_116)
  (single mean20_117))
  (join 118 1 1
  (single mean20_118)
  (single mean20_119))))

private theorem mean20_120 : tested data20 dataPacked20 false 120 = true :=
  numericM120 Numeric.ok_20_120_a4 Numeric.ok_20_120_a3 Numeric.ok_20_120_a2 Numeric.ok_20_120_b4 Numeric.ok_20_120_b3 Numeric.ok_20_120_b2
private theorem mean20_121 : tested data20 dataPacked20 false 121 = true :=
  numericM121 Numeric.ok_20_121_a4 Numeric.ok_20_121_a3 Numeric.ok_20_121_a2 Numeric.ok_20_121_b4 Numeric.ok_20_121_b3 Numeric.ok_20_121_b2
private theorem mean20_122 : tested data20 dataPacked20 false 122 = true :=
  numericM122 Numeric.ok_20_122_a4 Numeric.ok_20_122_a3 Numeric.ok_20_122_a2 Numeric.ok_20_122_b4 Numeric.ok_20_122_b3 Numeric.ok_20_122_b2
private theorem mean20_123 : tested data20 dataPacked20 false 123 = true :=
  numericM123 Numeric.ok_20_123_a4 Numeric.ok_20_123_a3 Numeric.ok_20_123_a2 Numeric.ok_20_123_b4 Numeric.ok_20_123_b3 Numeric.ok_20_123_b2
private theorem mean20_124 : tested data20 dataPacked20 false 124 = true :=
  numericM124 Numeric.ok_20_124_a4 Numeric.ok_20_124_a3 Numeric.ok_20_124_a2 Numeric.ok_20_124_b4 Numeric.ok_20_124_b3 Numeric.ok_20_124_b2
private theorem mean20_125 : tested data20 dataPacked20 false 125 = true :=
  numericM125 Numeric.ok_20_125_a4 Numeric.ok_20_125_a3 Numeric.ok_20_125_a2 Numeric.ok_20_125_b4 Numeric.ok_20_125_b3 Numeric.ok_20_125_b2
private theorem mean20_126 : tested data20 dataPacked20 false 126 = true :=
  numericM126 Numeric.ok_20_126_a4 Numeric.ok_20_126_a3 Numeric.ok_20_126_a2 Numeric.ok_20_126_b4 Numeric.ok_20_126_b3 Numeric.ok_20_126_b2
private theorem mean20_127 : tested data20 dataPacked20 false 127 = true :=
  numericM127 Numeric.ok_20_127_a4 Numeric.ok_20_127_a3 Numeric.ok_20_127_a2 Numeric.ok_20_127_b4 Numeric.ok_20_127_b3 Numeric.ok_20_127_b2

theorem spanM20V120 : Segment data20 dataPacked20 120 8 :=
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

private theorem mean20_128 : tested data20 dataPacked20 false 128 = true :=
  numericM128 Numeric.ok_20_128_a4 Numeric.ok_20_128_a3 Numeric.ok_20_128_a2 Numeric.ok_20_128_b4 Numeric.ok_20_128_b3 Numeric.ok_20_128_b2
private theorem mean20_129 : tested data20 dataPacked20 false 129 = true :=
  numericM129 Numeric.ok_20_129_a4 Numeric.ok_20_129_a3 Numeric.ok_20_129_a2 Numeric.ok_20_129_b4 Numeric.ok_20_129_b3 Numeric.ok_20_129_b2
private theorem mean20_130 : tested data20 dataPacked20 false 130 = true :=
  numericM130 Numeric.ok_20_130_a4 Numeric.ok_20_130_a3 Numeric.ok_20_130_a2 Numeric.ok_20_130_b4 Numeric.ok_20_130_b3 Numeric.ok_20_130_b2
private theorem mean20_131 : tested data20 dataPacked20 false 131 = true :=
  numericM131 Numeric.ok_20_131_a4 Numeric.ok_20_131_a3 Numeric.ok_20_131_a2 Numeric.ok_20_131_b4 Numeric.ok_20_131_b3 Numeric.ok_20_131_b2
private theorem mean20_132 : tested data20 dataPacked20 false 132 = true :=
  numericM132 Numeric.ok_20_132_a4 Numeric.ok_20_132_a3 Numeric.ok_20_132_a2 Numeric.ok_20_132_b4 Numeric.ok_20_132_b3 Numeric.ok_20_132_b2
private theorem mean20_133 : tested data20 dataPacked20 false 133 = true :=
  numericM133 Numeric.ok_20_133_a4 Numeric.ok_20_133_a3 Numeric.ok_20_133_a2 Numeric.ok_20_133_b4 Numeric.ok_20_133_b3 Numeric.ok_20_133_b2
private theorem mean20_134 : tested data20 dataPacked20 false 134 = true :=
  numericM134 Numeric.ok_20_134_a4 Numeric.ok_20_134_a3 Numeric.ok_20_134_a2 Numeric.ok_20_134_b4 Numeric.ok_20_134_b3 Numeric.ok_20_134_b2
private theorem mean20_135 : tested data20 dataPacked20 false 135 = true :=
  numericM135 Numeric.ok_20_135_a4 Numeric.ok_20_135_a3 Numeric.ok_20_135_a2 Numeric.ok_20_135_b4 Numeric.ok_20_135_b3 Numeric.ok_20_135_b2

theorem spanM20V128 : Segment data20 dataPacked20 128 8 :=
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


end Reservations.Exterior.CertKernel.Mixed
