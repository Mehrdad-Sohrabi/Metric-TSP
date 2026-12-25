import Reservations.MixVerify21
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M21V056
import Reservations.NumericMix.M21V064
import Reservations.NumericMix.M21V072
import Reservations.NumericMix.M21V080
import Reservations.NumericMix.M21V088
import Reservations.NumericMix.M21V096
import Reservations.NumericMix.M21V104
import Reservations.NumericMix.M21V128

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean21_056 : tested data21 dataPacked21 false 56 = true :=
  numericM056 Numeric.ok_21_056_a4 Numeric.ok_21_056_a3 Numeric.ok_21_056_a2 Numeric.ok_21_056_a1
private theorem mean21_057 : tested data21 dataPacked21 false 57 = true :=
  numericM057 Numeric.ok_21_057_a4 Numeric.ok_21_057_a3 Numeric.ok_21_057_a2 Numeric.ok_21_057_a1
private theorem mean21_058 : tested data21 dataPacked21 false 58 = true :=
  numericM058 Numeric.ok_21_058_a4 Numeric.ok_21_058_a3 Numeric.ok_21_058_a2 Numeric.ok_21_058_a1
private theorem mean21_059 : tested data21 dataPacked21 false 59 = true :=
  numericM059 Numeric.ok_21_059_a4 Numeric.ok_21_059_a3 Numeric.ok_21_059_a2 Numeric.ok_21_059_a1
private theorem mean21_060 : tested data21 dataPacked21 false 60 = true :=
  numericM060 Numeric.ok_21_060_a4 Numeric.ok_21_060_a3 Numeric.ok_21_060_a2 Numeric.ok_21_060_a1
private theorem mean21_061 : tested data21 dataPacked21 false 61 = true :=
  numericM061 Numeric.ok_21_061_a4 Numeric.ok_21_061_a3 Numeric.ok_21_061_a2 Numeric.ok_21_061_a1
private theorem mean21_062 : tested data21 dataPacked21 false 62 = true :=
  numericM062 Numeric.ok_21_062_a4 Numeric.ok_21_062_a3 Numeric.ok_21_062_a2 Numeric.ok_21_062_a1
private theorem mean21_063 : tested data21 dataPacked21 false 63 = true :=
  numericM063 Numeric.ok_21_063_a4 Numeric.ok_21_063_a3 Numeric.ok_21_063_a2 Numeric.ok_21_063_a1

theorem spanM21V056 : Segment data21 dataPacked21 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean21_056)
  (single mean21_057))
  (join 58 1 1
  (single mean21_058)
  (single mean21_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean21_060)
  (single mean21_061))
  (join 62 1 1
  (single mean21_062)
  (single mean21_063))))

private theorem mean21_064 : tested data21 dataPacked21 false 64 = true :=
  numericM064 Numeric.ok_21_064_a4 Numeric.ok_21_064_a3 Numeric.ok_21_064_a2 Numeric.ok_21_064_a1
private theorem mean21_065 : tested data21 dataPacked21 false 65 = true :=
  numericM065 Numeric.ok_21_065_a4 Numeric.ok_21_065_a3 Numeric.ok_21_065_a2 Numeric.ok_21_065_a1
private theorem mean21_066 : tested data21 dataPacked21 false 66 = true :=
  numericM066 Numeric.ok_21_066_a4 Numeric.ok_21_066_a3 Numeric.ok_21_066_a2 Numeric.ok_21_066_a1
private theorem mean21_067 : tested data21 dataPacked21 false 67 = true :=
  numericM067 Numeric.ok_21_067_a4 Numeric.ok_21_067_a3 Numeric.ok_21_067_a2 Numeric.ok_21_067_a1
private theorem mean21_068 : tested data21 dataPacked21 false 68 = true :=
  numericM068 Numeric.ok_21_068_a4 Numeric.ok_21_068_a3 Numeric.ok_21_068_a2 Numeric.ok_21_068_a1
private theorem mean21_069 : tested data21 dataPacked21 false 69 = true :=
  numericM069 Numeric.ok_21_069_a4 Numeric.ok_21_069_a3 Numeric.ok_21_069_a2 Numeric.ok_21_069_a1
private theorem mean21_070 : tested data21 dataPacked21 false 70 = true :=
  numericM070 Numeric.ok_21_070_a4 Numeric.ok_21_070_a3 Numeric.ok_21_070_a2 Numeric.ok_21_070_a1
private theorem mean21_071 : tested data21 dataPacked21 false 71 = true :=
  numericM071 Numeric.ok_21_071_a4 Numeric.ok_21_071_a3 Numeric.ok_21_071_a2 Numeric.ok_21_071_a1

theorem spanM21V064 : Segment data21 dataPacked21 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean21_064)
  (single mean21_065))
  (join 66 1 1
  (single mean21_066)
  (single mean21_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean21_068)
  (single mean21_069))
  (join 70 1 1
  (single mean21_070)
  (single mean21_071))))

private theorem mean21_072 : tested data21 dataPacked21 false 72 = true :=
  numericM072 Numeric.ok_21_072_a4 Numeric.ok_21_072_a3 Numeric.ok_21_072_a2 Numeric.ok_21_072_a1
private theorem mean21_073 : tested data21 dataPacked21 false 73 = true :=
  numericM073 Numeric.ok_21_073_a4 Numeric.ok_21_073_a3 Numeric.ok_21_073_a2 Numeric.ok_21_073_a1
private theorem mean21_074 : tested data21 dataPacked21 false 74 = true :=
  numericM074 Numeric.ok_21_074_a4 Numeric.ok_21_074_a3 Numeric.ok_21_074_a2 Numeric.ok_21_074_a1
private theorem mean21_075 : tested data21 dataPacked21 false 75 = true :=
  numericM075 Numeric.ok_21_075_a4 Numeric.ok_21_075_a3 Numeric.ok_21_075_a2 Numeric.ok_21_075_a1
private theorem mean21_076 : tested data21 dataPacked21 false 76 = true :=
  numericM076 Numeric.ok_21_076_a4 Numeric.ok_21_076_a3 Numeric.ok_21_076_a2 Numeric.ok_21_076_a1
private theorem mean21_077 : tested data21 dataPacked21 false 77 = true :=
  numericM077 Numeric.ok_21_077_a4 Numeric.ok_21_077_a3 Numeric.ok_21_077_a2 Numeric.ok_21_077_a1
private theorem mean21_078 : tested data21 dataPacked21 false 78 = true :=
  numericM078 Numeric.ok_21_078_a4 Numeric.ok_21_078_a3 Numeric.ok_21_078_a2 Numeric.ok_21_078_a1
private theorem mean21_079 : tested data21 dataPacked21 false 79 = true :=
  numericM079 Numeric.ok_21_079_a4 Numeric.ok_21_079_a3 Numeric.ok_21_079_a2 Numeric.ok_21_079_a1

theorem spanM21V072 : Segment data21 dataPacked21 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean21_072)
  (single mean21_073))
  (join 74 1 1
  (single mean21_074)
  (single mean21_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean21_076)
  (single mean21_077))
  (join 78 1 1
  (single mean21_078)
  (single mean21_079))))

private theorem mean21_080 : tested data21 dataPacked21 false 80 = true :=
  numericM080 Numeric.ok_21_080_a4 Numeric.ok_21_080_a3 Numeric.ok_21_080_a2 Numeric.ok_21_080_a1
private theorem mean21_081 : tested data21 dataPacked21 false 81 = true :=
  numericM081 Numeric.ok_21_081_a4 Numeric.ok_21_081_a3 Numeric.ok_21_081_a2 Numeric.ok_21_081_a1
private theorem mean21_082 : tested data21 dataPacked21 false 82 = true :=
  numericM082 Numeric.ok_21_082_a4 Numeric.ok_21_082_a3 Numeric.ok_21_082_a2 Numeric.ok_21_082_a1
private theorem mean21_083 : tested data21 dataPacked21 false 83 = true :=
  numericM083 Numeric.ok_21_083_a4 Numeric.ok_21_083_a3 Numeric.ok_21_083_a2 Numeric.ok_21_083_a1
private theorem mean21_084 : tested data21 dataPacked21 false 84 = true :=
  numericM084 Numeric.ok_21_084_a4 Numeric.ok_21_084_a3 Numeric.ok_21_084_a2 Numeric.ok_21_084_a1
private theorem mean21_085 : tested data21 dataPacked21 false 85 = true :=
  numericM085 Numeric.ok_21_085_a4 Numeric.ok_21_085_a3 Numeric.ok_21_085_a2 Numeric.ok_21_085_a1
private theorem mean21_086 : tested data21 dataPacked21 false 86 = true :=
  numericM086 Numeric.ok_21_086_a4 Numeric.ok_21_086_a3 Numeric.ok_21_086_a2 Numeric.ok_21_086_a1
private theorem mean21_087 : tested data21 dataPacked21 false 87 = true :=
  numericM087 Numeric.ok_21_087_a4 Numeric.ok_21_087_a3 Numeric.ok_21_087_a2 Numeric.ok_21_087_a1

theorem spanM21V080 : Segment data21 dataPacked21 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean21_080)
  (single mean21_081))
  (join 82 1 1
  (single mean21_082)
  (single mean21_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean21_084)
  (single mean21_085))
  (join 86 1 1
  (single mean21_086)
  (single mean21_087))))

private theorem mean21_088 : tested data21 dataPacked21 false 88 = true :=
  numericM088 Numeric.ok_21_088_a4 Numeric.ok_21_088_a3 Numeric.ok_21_088_a2 Numeric.ok_21_088_a1
private theorem mean21_089 : tested data21 dataPacked21 false 89 = true :=
  numericM089 Numeric.ok_21_089_a4 Numeric.ok_21_089_a3 Numeric.ok_21_089_a2 Numeric.ok_21_089_a1
private theorem mean21_090 : tested data21 dataPacked21 false 90 = true :=
  numericM090 Numeric.ok_21_090_a4 Numeric.ok_21_090_a3 Numeric.ok_21_090_a2 Numeric.ok_21_090_a1
private theorem mean21_091 : tested data21 dataPacked21 false 91 = true :=
  numericM091 Numeric.ok_21_091_a4 Numeric.ok_21_091_a3 Numeric.ok_21_091_a2 Numeric.ok_21_091_a1
private theorem mean21_092 : tested data21 dataPacked21 false 92 = true :=
  numericM092 Numeric.ok_21_092_a4 Numeric.ok_21_092_a3 Numeric.ok_21_092_a2 Numeric.ok_21_092_a1
private theorem mean21_093 : tested data21 dataPacked21 false 93 = true :=
  numericM093 Numeric.ok_21_093_a4 Numeric.ok_21_093_a3 Numeric.ok_21_093_a2 Numeric.ok_21_093_a1
private theorem mean21_094 : tested data21 dataPacked21 false 94 = true :=
  numericM094 Numeric.ok_21_094_a4 Numeric.ok_21_094_a3 Numeric.ok_21_094_a2 Numeric.ok_21_094_a1
private theorem mean21_095 : tested data21 dataPacked21 false 95 = true :=
  numericM095 Numeric.ok_21_095_a4 Numeric.ok_21_095_a3 Numeric.ok_21_095_a2 Numeric.ok_21_095_a1

theorem spanM21V088 : Segment data21 dataPacked21 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean21_088)
  (single mean21_089))
  (join 90 1 1
  (single mean21_090)
  (single mean21_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean21_092)
  (single mean21_093))
  (join 94 1 1
  (single mean21_094)
  (single mean21_095))))

private theorem mean21_096 : tested data21 dataPacked21 false 96 = true :=
  numericM096 Numeric.ok_21_096_a4 Numeric.ok_21_096_a3 Numeric.ok_21_096_a2 Numeric.ok_21_096_a1
private theorem mean21_097 : tested data21 dataPacked21 false 97 = true :=
  numericM097 Numeric.ok_21_097_a4 Numeric.ok_21_097_a3 Numeric.ok_21_097_a2 Numeric.ok_21_097_a1
private theorem mean21_098 : tested data21 dataPacked21 false 98 = true :=
  numericM098 Numeric.ok_21_098_a4 Numeric.ok_21_098_a3 Numeric.ok_21_098_a2 Numeric.ok_21_098_a1
private theorem mean21_099 : tested data21 dataPacked21 false 99 = true :=
  numericM099 Numeric.ok_21_099_a4 Numeric.ok_21_099_a3 Numeric.ok_21_099_a2 Numeric.ok_21_099_a1
private theorem mean21_100 : tested data21 dataPacked21 false 100 = true :=
  numericM100 Numeric.ok_21_100_a4 Numeric.ok_21_100_a3 Numeric.ok_21_100_a2 Numeric.ok_21_100_b4 Numeric.ok_21_100_b3 Numeric.ok_21_100_b2
private theorem mean21_101 : tested data21 dataPacked21 false 101 = true :=
  numericM101 Numeric.ok_21_101_a4 Numeric.ok_21_101_a3 Numeric.ok_21_101_a2 Numeric.ok_21_101_b4 Numeric.ok_21_101_b3 Numeric.ok_21_101_b2
private theorem mean21_102 : tested data21 dataPacked21 false 102 = true :=
  numericM102 Numeric.ok_21_102_a4 Numeric.ok_21_102_a3 Numeric.ok_21_102_a2 Numeric.ok_21_102_b4 Numeric.ok_21_102_b3 Numeric.ok_21_102_b2
private theorem mean21_103 : tested data21 dataPacked21 false 103 = true :=
  numericM103 Numeric.ok_21_103_a4 Numeric.ok_21_103_a3 Numeric.ok_21_103_a2 Numeric.ok_21_103_b4 Numeric.ok_21_103_b3 Numeric.ok_21_103_b2

theorem spanM21V096 : Segment data21 dataPacked21 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean21_096)
  (single mean21_097))
  (join 98 1 1
  (single mean21_098)
  (single mean21_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean21_100)
  (single mean21_101))
  (join 102 1 1
  (single mean21_102)
  (single mean21_103))))

private theorem mean21_104 : tested data21 dataPacked21 false 104 = true :=
  numericM104 Numeric.ok_21_104_a4 Numeric.ok_21_104_a3 Numeric.ok_21_104_a2 Numeric.ok_21_104_b4 Numeric.ok_21_104_b3 Numeric.ok_21_104_b2
private theorem mean21_105 : tested data21 dataPacked21 false 105 = true :=
  numericM105 Numeric.ok_21_105_a4 Numeric.ok_21_105_a3 Numeric.ok_21_105_a2 Numeric.ok_21_105_b4 Numeric.ok_21_105_b3 Numeric.ok_21_105_b2
private theorem mean21_106 : tested data21 dataPacked21 false 106 = true :=
  numericM106 Numeric.ok_21_106_a4 Numeric.ok_21_106_a3 Numeric.ok_21_106_a2 Numeric.ok_21_106_b4 Numeric.ok_21_106_b3 Numeric.ok_21_106_b2
private theorem mean21_107 : tested data21 dataPacked21 false 107 = true :=
  numericM107 Numeric.ok_21_107_a4 Numeric.ok_21_107_a3 Numeric.ok_21_107_a2 Numeric.ok_21_107_b4 Numeric.ok_21_107_b3 Numeric.ok_21_107_b2
private theorem mean21_108 : tested data21 dataPacked21 false 108 = true :=
  numericM108 Numeric.ok_21_108_a4 Numeric.ok_21_108_a3 Numeric.ok_21_108_a2 Numeric.ok_21_108_b4 Numeric.ok_21_108_b3 Numeric.ok_21_108_b2
private theorem mean21_109 : tested data21 dataPacked21 false 109 = true :=
  numericM109 Numeric.ok_21_109_a4 Numeric.ok_21_109_a3 Numeric.ok_21_109_a2 Numeric.ok_21_109_b4 Numeric.ok_21_109_b3 Numeric.ok_21_109_b2
private theorem mean21_110 : tested data21 dataPacked21 false 110 = true :=
  numericM110 Numeric.ok_21_110_a4 Numeric.ok_21_110_a3 Numeric.ok_21_110_a2 Numeric.ok_21_110_b4 Numeric.ok_21_110_b3 Numeric.ok_21_110_b2
private theorem mean21_111 : tested data21 dataPacked21 false 111 = true :=
  numericM111 Numeric.ok_21_111_a4 Numeric.ok_21_111_a3 Numeric.ok_21_111_a2 Numeric.ok_21_111_b4 Numeric.ok_21_111_b3 Numeric.ok_21_111_b2

theorem spanM21V104 : Segment data21 dataPacked21 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean21_104)
  (single mean21_105))
  (join 106 1 1
  (single mean21_106)
  (single mean21_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean21_108)
  (single mean21_109))
  (join 110 1 1
  (single mean21_110)
  (single mean21_111))))

private theorem mean21_128 : tested data21 dataPacked21 false 128 = true :=
  numericM128 Numeric.ok_21_128_a4 Numeric.ok_21_128_a3 Numeric.ok_21_128_a2 Numeric.ok_21_128_b4 Numeric.ok_21_128_b3 Numeric.ok_21_128_b2
private theorem mean21_129 : tested data21 dataPacked21 false 129 = true :=
  numericM129 Numeric.ok_21_129_a4 Numeric.ok_21_129_a3 Numeric.ok_21_129_a2 Numeric.ok_21_129_b4 Numeric.ok_21_129_b3 Numeric.ok_21_129_b2
private theorem mean21_130 : tested data21 dataPacked21 false 130 = true :=
  numericM130 Numeric.ok_21_130_a4 Numeric.ok_21_130_a3 Numeric.ok_21_130_a2 Numeric.ok_21_130_b4 Numeric.ok_21_130_b3 Numeric.ok_21_130_b2
private theorem mean21_131 : tested data21 dataPacked21 false 131 = true :=
  numericM131 Numeric.ok_21_131_a4 Numeric.ok_21_131_a3 Numeric.ok_21_131_a2 Numeric.ok_21_131_b4 Numeric.ok_21_131_b3 Numeric.ok_21_131_b2
private theorem mean21_132 : tested data21 dataPacked21 false 132 = true :=
  numericM132 Numeric.ok_21_132_a4 Numeric.ok_21_132_a3 Numeric.ok_21_132_a2 Numeric.ok_21_132_b4 Numeric.ok_21_132_b3 Numeric.ok_21_132_b2
private theorem mean21_133 : tested data21 dataPacked21 false 133 = true :=
  numericM133 Numeric.ok_21_133_a4 Numeric.ok_21_133_a3 Numeric.ok_21_133_a2 Numeric.ok_21_133_b4 Numeric.ok_21_133_b3 Numeric.ok_21_133_b2
private theorem mean21_134 : tested data21 dataPacked21 false 134 = true :=
  numericM134 Numeric.ok_21_134_a4 Numeric.ok_21_134_a3 Numeric.ok_21_134_a2 Numeric.ok_21_134_b4 Numeric.ok_21_134_b3 Numeric.ok_21_134_b2
private theorem mean21_135 : tested data21 dataPacked21 false 135 = true :=
  numericM135 Numeric.ok_21_135_a4 Numeric.ok_21_135_a3 Numeric.ok_21_135_a2 Numeric.ok_21_135_b4 Numeric.ok_21_135_b3 Numeric.ok_21_135_b2

theorem spanM21V128 : Segment data21 dataPacked21 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean21_128)
  (single mean21_129))
  (join 130 1 1
  (single mean21_130)
  (single mean21_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean21_132)
  (single mean21_133))
  (join 134 1 1
  (single mean21_134)
  (single mean21_135))))


end Reservations.Exterior.CertKernel.Mixed
