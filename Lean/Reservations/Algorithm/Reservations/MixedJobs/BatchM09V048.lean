import Reservations.MixVerify09
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M09V048
import Reservations.NumericMix.M09V056
import Reservations.NumericMix.M09V064
import Reservations.NumericMix.M09V080
import Reservations.NumericMix.M09V088
import Reservations.NumericMix.M09V096
import Reservations.NumericMix.M09V104
import Reservations.NumericMix.M09V112

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean09_048 : tested data09 dataPacked09 false 48 = true :=
  numericM048 Numeric.ok_09_048_a4 Numeric.ok_09_048_a3 Numeric.ok_09_048_a2 Numeric.ok_09_048_a1
private theorem mean09_049 : tested data09 dataPacked09 false 49 = true :=
  numericM049 Numeric.ok_09_049_a4 Numeric.ok_09_049_a3 Numeric.ok_09_049_a2 Numeric.ok_09_049_a1
private theorem mean09_050 : tested data09 dataPacked09 false 50 = true :=
  numericM050 Numeric.ok_09_050_a4 Numeric.ok_09_050_a3 Numeric.ok_09_050_a2 Numeric.ok_09_050_a1
private theorem mean09_051 : tested data09 dataPacked09 false 51 = true :=
  numericM051 Numeric.ok_09_051_a4 Numeric.ok_09_051_a3 Numeric.ok_09_051_a2 Numeric.ok_09_051_a1
private theorem mean09_052 : tested data09 dataPacked09 false 52 = true :=
  numericM052 Numeric.ok_09_052_a4 Numeric.ok_09_052_a3 Numeric.ok_09_052_a2 Numeric.ok_09_052_a1
private theorem mean09_053 : tested data09 dataPacked09 false 53 = true :=
  numericM053 Numeric.ok_09_053_a4 Numeric.ok_09_053_a3 Numeric.ok_09_053_a2 Numeric.ok_09_053_a1
private theorem mean09_054 : tested data09 dataPacked09 false 54 = true :=
  numericM054 Numeric.ok_09_054_a4 Numeric.ok_09_054_a3 Numeric.ok_09_054_a2 Numeric.ok_09_054_a1
private theorem mean09_055 : tested data09 dataPacked09 false 55 = true :=
  numericM055 Numeric.ok_09_055_a4 Numeric.ok_09_055_a3 Numeric.ok_09_055_a2 Numeric.ok_09_055_a1

theorem spanM09V048 : Segment data09 dataPacked09 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean09_048)
  (single mean09_049))
  (join 50 1 1
  (single mean09_050)
  (single mean09_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean09_052)
  (single mean09_053))
  (join 54 1 1
  (single mean09_054)
  (single mean09_055))))

private theorem mean09_056 : tested data09 dataPacked09 false 56 = true :=
  numericM056 Numeric.ok_09_056_a4 Numeric.ok_09_056_a3 Numeric.ok_09_056_a2 Numeric.ok_09_056_a1
private theorem mean09_057 : tested data09 dataPacked09 false 57 = true :=
  numericM057 Numeric.ok_09_057_a4 Numeric.ok_09_057_a3 Numeric.ok_09_057_a2 Numeric.ok_09_057_a1
private theorem mean09_058 : tested data09 dataPacked09 false 58 = true :=
  numericM058 Numeric.ok_09_058_a4 Numeric.ok_09_058_a3 Numeric.ok_09_058_a2 Numeric.ok_09_058_a1
private theorem mean09_059 : tested data09 dataPacked09 false 59 = true :=
  numericM059 Numeric.ok_09_059_a4 Numeric.ok_09_059_a3 Numeric.ok_09_059_a2 Numeric.ok_09_059_a1
private theorem mean09_060 : tested data09 dataPacked09 false 60 = true :=
  numericM060 Numeric.ok_09_060_a4 Numeric.ok_09_060_a3 Numeric.ok_09_060_a2 Numeric.ok_09_060_a1
private theorem mean09_061 : tested data09 dataPacked09 false 61 = true :=
  numericM061 Numeric.ok_09_061_a4 Numeric.ok_09_061_a3 Numeric.ok_09_061_a2 Numeric.ok_09_061_a1
private theorem mean09_062 : tested data09 dataPacked09 false 62 = true :=
  numericM062 Numeric.ok_09_062_a4 Numeric.ok_09_062_a3 Numeric.ok_09_062_a2 Numeric.ok_09_062_a1
private theorem mean09_063 : tested data09 dataPacked09 false 63 = true :=
  numericM063 Numeric.ok_09_063_a4 Numeric.ok_09_063_a3 Numeric.ok_09_063_a2 Numeric.ok_09_063_a1

theorem spanM09V056 : Segment data09 dataPacked09 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean09_056)
  (single mean09_057))
  (join 58 1 1
  (single mean09_058)
  (single mean09_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean09_060)
  (single mean09_061))
  (join 62 1 1
  (single mean09_062)
  (single mean09_063))))

private theorem mean09_064 : tested data09 dataPacked09 false 64 = true :=
  numericM064 Numeric.ok_09_064_a4 Numeric.ok_09_064_a3 Numeric.ok_09_064_a2 Numeric.ok_09_064_a1
private theorem mean09_065 : tested data09 dataPacked09 false 65 = true :=
  numericM065 Numeric.ok_09_065_a4 Numeric.ok_09_065_a3 Numeric.ok_09_065_a2 Numeric.ok_09_065_a1
private theorem mean09_066 : tested data09 dataPacked09 false 66 = true :=
  numericM066 Numeric.ok_09_066_a4 Numeric.ok_09_066_a3 Numeric.ok_09_066_a2 Numeric.ok_09_066_a1
private theorem mean09_067 : tested data09 dataPacked09 false 67 = true :=
  numericM067 Numeric.ok_09_067_a4 Numeric.ok_09_067_a3 Numeric.ok_09_067_a2 Numeric.ok_09_067_a1
private theorem mean09_068 : tested data09 dataPacked09 false 68 = true :=
  numericM068 Numeric.ok_09_068_a4 Numeric.ok_09_068_a3 Numeric.ok_09_068_a2 Numeric.ok_09_068_a1
private theorem mean09_069 : tested data09 dataPacked09 false 69 = true :=
  numericM069 Numeric.ok_09_069_a4 Numeric.ok_09_069_a3 Numeric.ok_09_069_a2 Numeric.ok_09_069_a1
private theorem mean09_070 : tested data09 dataPacked09 false 70 = true :=
  numericM070 Numeric.ok_09_070_a4 Numeric.ok_09_070_a3 Numeric.ok_09_070_a2 Numeric.ok_09_070_a1
private theorem mean09_071 : tested data09 dataPacked09 false 71 = true :=
  numericM071 Numeric.ok_09_071_a4 Numeric.ok_09_071_a3 Numeric.ok_09_071_a2 Numeric.ok_09_071_a1

theorem spanM09V064 : Segment data09 dataPacked09 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean09_064)
  (single mean09_065))
  (join 66 1 1
  (single mean09_066)
  (single mean09_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean09_068)
  (single mean09_069))
  (join 70 1 1
  (single mean09_070)
  (single mean09_071))))

private theorem mean09_080 : tested data09 dataPacked09 false 80 = true :=
  numericM080 Numeric.ok_09_080_a4 Numeric.ok_09_080_a3 Numeric.ok_09_080_a2 Numeric.ok_09_080_a1
private theorem mean09_081 : tested data09 dataPacked09 false 81 = true :=
  numericM081 Numeric.ok_09_081_a4 Numeric.ok_09_081_a3 Numeric.ok_09_081_a2 Numeric.ok_09_081_a1
private theorem mean09_082 : tested data09 dataPacked09 false 82 = true :=
  numericM082 Numeric.ok_09_082_a4 Numeric.ok_09_082_a3 Numeric.ok_09_082_a2 Numeric.ok_09_082_a1
private theorem mean09_083 : tested data09 dataPacked09 false 83 = true :=
  numericM083 Numeric.ok_09_083_a4 Numeric.ok_09_083_a3 Numeric.ok_09_083_a2 Numeric.ok_09_083_a1
private theorem mean09_084 : tested data09 dataPacked09 false 84 = true :=
  numericM084 Numeric.ok_09_084_a4 Numeric.ok_09_084_a3 Numeric.ok_09_084_a2 Numeric.ok_09_084_a1
private theorem mean09_085 : tested data09 dataPacked09 false 85 = true :=
  numericM085 Numeric.ok_09_085_a4 Numeric.ok_09_085_a3 Numeric.ok_09_085_a2 Numeric.ok_09_085_a1
private theorem mean09_086 : tested data09 dataPacked09 false 86 = true :=
  numericM086 Numeric.ok_09_086_a4 Numeric.ok_09_086_a3 Numeric.ok_09_086_a2 Numeric.ok_09_086_a1
private theorem mean09_087 : tested data09 dataPacked09 false 87 = true :=
  numericM087 Numeric.ok_09_087_a4 Numeric.ok_09_087_a3 Numeric.ok_09_087_a2 Numeric.ok_09_087_a1

theorem spanM09V080 : Segment data09 dataPacked09 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean09_080)
  (single mean09_081))
  (join 82 1 1
  (single mean09_082)
  (single mean09_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean09_084)
  (single mean09_085))
  (join 86 1 1
  (single mean09_086)
  (single mean09_087))))

private theorem mean09_088 : tested data09 dataPacked09 false 88 = true :=
  numericM088 Numeric.ok_09_088_a4 Numeric.ok_09_088_a3 Numeric.ok_09_088_a2 Numeric.ok_09_088_a1
private theorem mean09_089 : tested data09 dataPacked09 false 89 = true :=
  numericM089 Numeric.ok_09_089_a4 Numeric.ok_09_089_a3 Numeric.ok_09_089_a2 Numeric.ok_09_089_a1
private theorem mean09_090 : tested data09 dataPacked09 false 90 = true :=
  numericM090 Numeric.ok_09_090_a4 Numeric.ok_09_090_a3 Numeric.ok_09_090_a2 Numeric.ok_09_090_a1
private theorem mean09_091 : tested data09 dataPacked09 false 91 = true :=
  numericM091 Numeric.ok_09_091_a4 Numeric.ok_09_091_a3 Numeric.ok_09_091_a2 Numeric.ok_09_091_a1
private theorem mean09_092 : tested data09 dataPacked09 false 92 = true :=
  numericM092 Numeric.ok_09_092_a4 Numeric.ok_09_092_a3 Numeric.ok_09_092_a2 Numeric.ok_09_092_a1
private theorem mean09_093 : tested data09 dataPacked09 false 93 = true :=
  numericM093 Numeric.ok_09_093_a4 Numeric.ok_09_093_a3 Numeric.ok_09_093_a2 Numeric.ok_09_093_a1
private theorem mean09_094 : tested data09 dataPacked09 false 94 = true :=
  numericM094 Numeric.ok_09_094_a4 Numeric.ok_09_094_a3 Numeric.ok_09_094_a2 Numeric.ok_09_094_a1
private theorem mean09_095 : tested data09 dataPacked09 false 95 = true :=
  numericM095 Numeric.ok_09_095_a4 Numeric.ok_09_095_a3 Numeric.ok_09_095_a2 Numeric.ok_09_095_a1

theorem spanM09V088 : Segment data09 dataPacked09 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean09_088)
  (single mean09_089))
  (join 90 1 1
  (single mean09_090)
  (single mean09_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean09_092)
  (single mean09_093))
  (join 94 1 1
  (single mean09_094)
  (single mean09_095))))

private theorem mean09_096 : tested data09 dataPacked09 false 96 = true :=
  numericM096 Numeric.ok_09_096_a4 Numeric.ok_09_096_a3 Numeric.ok_09_096_a2 Numeric.ok_09_096_a1
private theorem mean09_097 : tested data09 dataPacked09 false 97 = true :=
  numericM097 Numeric.ok_09_097_a4 Numeric.ok_09_097_a3 Numeric.ok_09_097_a2 Numeric.ok_09_097_a1
private theorem mean09_098 : tested data09 dataPacked09 false 98 = true :=
  numericM098 Numeric.ok_09_098_a4 Numeric.ok_09_098_a3 Numeric.ok_09_098_a2 Numeric.ok_09_098_a1
private theorem mean09_099 : tested data09 dataPacked09 false 99 = true :=
  numericM099 Numeric.ok_09_099_a4 Numeric.ok_09_099_a3 Numeric.ok_09_099_a2 Numeric.ok_09_099_a1
private theorem mean09_100 : tested data09 dataPacked09 false 100 = true :=
  numericM100 Numeric.ok_09_100_a4 Numeric.ok_09_100_a3 Numeric.ok_09_100_a2 Numeric.ok_09_100_b4 Numeric.ok_09_100_b3 Numeric.ok_09_100_b2
private theorem mean09_101 : tested data09 dataPacked09 false 101 = true :=
  numericM101 Numeric.ok_09_101_a4 Numeric.ok_09_101_a3 Numeric.ok_09_101_a2 Numeric.ok_09_101_b4 Numeric.ok_09_101_b3 Numeric.ok_09_101_b2
private theorem mean09_102 : tested data09 dataPacked09 false 102 = true :=
  numericM102 Numeric.ok_09_102_a4 Numeric.ok_09_102_a3 Numeric.ok_09_102_a2 Numeric.ok_09_102_b4 Numeric.ok_09_102_b3 Numeric.ok_09_102_b2
private theorem mean09_103 : tested data09 dataPacked09 false 103 = true :=
  numericM103 Numeric.ok_09_103_a4 Numeric.ok_09_103_a3 Numeric.ok_09_103_a2 Numeric.ok_09_103_b4 Numeric.ok_09_103_b3 Numeric.ok_09_103_b2

theorem spanM09V096 : Segment data09 dataPacked09 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean09_096)
  (single mean09_097))
  (join 98 1 1
  (single mean09_098)
  (single mean09_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean09_100)
  (single mean09_101))
  (join 102 1 1
  (single mean09_102)
  (single mean09_103))))

private theorem mean09_104 : tested data09 dataPacked09 false 104 = true :=
  numericM104 Numeric.ok_09_104_a4 Numeric.ok_09_104_a3 Numeric.ok_09_104_a2 Numeric.ok_09_104_b4 Numeric.ok_09_104_b3 Numeric.ok_09_104_b2
private theorem mean09_105 : tested data09 dataPacked09 false 105 = true :=
  numericM105 Numeric.ok_09_105_a4 Numeric.ok_09_105_a3 Numeric.ok_09_105_a2 Numeric.ok_09_105_b4 Numeric.ok_09_105_b3 Numeric.ok_09_105_b2
private theorem mean09_106 : tested data09 dataPacked09 false 106 = true :=
  numericM106 Numeric.ok_09_106_a4 Numeric.ok_09_106_a3 Numeric.ok_09_106_a2 Numeric.ok_09_106_b4 Numeric.ok_09_106_b3 Numeric.ok_09_106_b2
private theorem mean09_107 : tested data09 dataPacked09 false 107 = true :=
  numericM107 Numeric.ok_09_107_a4 Numeric.ok_09_107_a3 Numeric.ok_09_107_a2 Numeric.ok_09_107_b4 Numeric.ok_09_107_b3 Numeric.ok_09_107_b2
private theorem mean09_108 : tested data09 dataPacked09 false 108 = true :=
  numericM108 Numeric.ok_09_108_a4 Numeric.ok_09_108_a3 Numeric.ok_09_108_a2 Numeric.ok_09_108_b4 Numeric.ok_09_108_b3 Numeric.ok_09_108_b2
private theorem mean09_109 : tested data09 dataPacked09 false 109 = true :=
  numericM109 Numeric.ok_09_109_a4 Numeric.ok_09_109_a3 Numeric.ok_09_109_a2 Numeric.ok_09_109_b4 Numeric.ok_09_109_b3 Numeric.ok_09_109_b2
private theorem mean09_110 : tested data09 dataPacked09 false 110 = true :=
  numericM110 Numeric.ok_09_110_a4 Numeric.ok_09_110_a3 Numeric.ok_09_110_a2 Numeric.ok_09_110_b4 Numeric.ok_09_110_b3 Numeric.ok_09_110_b2
private theorem mean09_111 : tested data09 dataPacked09 false 111 = true :=
  numericM111 Numeric.ok_09_111_a4 Numeric.ok_09_111_a3 Numeric.ok_09_111_a2 Numeric.ok_09_111_b4 Numeric.ok_09_111_b3 Numeric.ok_09_111_b2

theorem spanM09V104 : Segment data09 dataPacked09 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean09_104)
  (single mean09_105))
  (join 106 1 1
  (single mean09_106)
  (single mean09_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean09_108)
  (single mean09_109))
  (join 110 1 1
  (single mean09_110)
  (single mean09_111))))

private theorem mean09_112 : tested data09 dataPacked09 false 112 = true :=
  numericM112 Numeric.ok_09_112_a4 Numeric.ok_09_112_a3 Numeric.ok_09_112_a2 Numeric.ok_09_112_b4 Numeric.ok_09_112_b3 Numeric.ok_09_112_b2
private theorem mean09_113 : tested data09 dataPacked09 false 113 = true :=
  numericM113 Numeric.ok_09_113_a4 Numeric.ok_09_113_a3 Numeric.ok_09_113_a2 Numeric.ok_09_113_b4 Numeric.ok_09_113_b3 Numeric.ok_09_113_b2
private theorem mean09_114 : tested data09 dataPacked09 false 114 = true :=
  numericM114 Numeric.ok_09_114_a4 Numeric.ok_09_114_a3 Numeric.ok_09_114_a2 Numeric.ok_09_114_b4 Numeric.ok_09_114_b3 Numeric.ok_09_114_b2
private theorem mean09_115 : tested data09 dataPacked09 false 115 = true :=
  numericM115 Numeric.ok_09_115_a4 Numeric.ok_09_115_a3 Numeric.ok_09_115_a2 Numeric.ok_09_115_b4 Numeric.ok_09_115_b3 Numeric.ok_09_115_b2
private theorem mean09_116 : tested data09 dataPacked09 false 116 = true :=
  numericM116 Numeric.ok_09_116_a4 Numeric.ok_09_116_a3 Numeric.ok_09_116_a2 Numeric.ok_09_116_b4 Numeric.ok_09_116_b3 Numeric.ok_09_116_b2
private theorem mean09_117 : tested data09 dataPacked09 false 117 = true :=
  numericM117 Numeric.ok_09_117_a4 Numeric.ok_09_117_a3 Numeric.ok_09_117_a2 Numeric.ok_09_117_b4 Numeric.ok_09_117_b3 Numeric.ok_09_117_b2
private theorem mean09_118 : tested data09 dataPacked09 false 118 = true :=
  numericM118 Numeric.ok_09_118_a4 Numeric.ok_09_118_a3 Numeric.ok_09_118_a2 Numeric.ok_09_118_b4 Numeric.ok_09_118_b3 Numeric.ok_09_118_b2
private theorem mean09_119 : tested data09 dataPacked09 false 119 = true :=
  numericM119 Numeric.ok_09_119_a4 Numeric.ok_09_119_a3 Numeric.ok_09_119_a2 Numeric.ok_09_119_b4 Numeric.ok_09_119_b3 Numeric.ok_09_119_b2

theorem spanM09V112 : Segment data09 dataPacked09 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean09_112)
  (single mean09_113))
  (join 114 1 1
  (single mean09_114)
  (single mean09_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean09_116)
  (single mean09_117))
  (join 118 1 1
  (single mean09_118)
  (single mean09_119))))


end Reservations.Exterior.CertKernel.Mixed
