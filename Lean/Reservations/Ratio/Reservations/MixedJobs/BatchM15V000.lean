import Reservations.MixVerify15
import Reservations.TestM000
import Reservations.TestM080
import Reservations.TestS080
import Reservations.NumericMix.M15V000
import Reservations.NumericMix.M15V008
import Reservations.NumericMix.M15V056
import Reservations.NumericMix.M15V064
import Reservations.NumericMix.M15V080
import Reservations.NumericMix.M15V088
import Reservations.NumericMix.M15V096
import Reservations.NumericMix.M15V112

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean15_000 : tested data15 dataPacked15 false 0 = true :=
  numericM000 Numeric.ok_15_000_a4 Numeric.ok_15_000_a3 Numeric.ok_15_000_a2 Numeric.ok_15_000_a1
private theorem mean15_001 : tested data15 dataPacked15 false 1 = true :=
  numericM001 Numeric.ok_15_001_a4 Numeric.ok_15_001_a3 Numeric.ok_15_001_a2 Numeric.ok_15_001_a1
private theorem mean15_002 : tested data15 dataPacked15 false 2 = true :=
  numericM002 Numeric.ok_15_002_a4 Numeric.ok_15_002_a3 Numeric.ok_15_002_a2 Numeric.ok_15_002_a1
private theorem mean15_003 : tested data15 dataPacked15 false 3 = true :=
  numericM003 Numeric.ok_15_003_a4 Numeric.ok_15_003_a3 Numeric.ok_15_003_a2 Numeric.ok_15_003_a1
private theorem mean15_004 : tested data15 dataPacked15 false 4 = true :=
  numericM004 Numeric.ok_15_004_a4 Numeric.ok_15_004_a3 Numeric.ok_15_004_a2 Numeric.ok_15_004_a1
private theorem mean15_005 : tested data15 dataPacked15 false 5 = true :=
  numericM005 Numeric.ok_15_005_a4 Numeric.ok_15_005_a3 Numeric.ok_15_005_a2 Numeric.ok_15_005_a1
private theorem mean15_006 : tested data15 dataPacked15 false 6 = true :=
  numericM006 Numeric.ok_15_006_a4 Numeric.ok_15_006_a3 Numeric.ok_15_006_a2 Numeric.ok_15_006_a1
private theorem mean15_007 : tested data15 dataPacked15 false 7 = true :=
  numericM007 Numeric.ok_15_007_a4 Numeric.ok_15_007_a3 Numeric.ok_15_007_a2 Numeric.ok_15_007_a1

theorem spanM15V000 : Segment data15 dataPacked15 0 8 :=
  (join 0 4 4
  (join 0 2 2
  (join 0 1 1
  (single mean15_000)
  (single mean15_001))
  (join 2 1 1
  (single mean15_002)
  (single mean15_003)))
  (join 4 2 2
  (join 4 1 1
  (single mean15_004)
  (single mean15_005))
  (join 6 1 1
  (single mean15_006)
  (single mean15_007))))

private theorem mean15_008 : tested data15 dataPacked15 false 8 = true :=
  numericM008 Numeric.ok_15_008_a4 Numeric.ok_15_008_a3 Numeric.ok_15_008_a2 Numeric.ok_15_008_a1
private theorem mean15_009 : tested data15 dataPacked15 false 9 = true :=
  numericM009 Numeric.ok_15_009_a4 Numeric.ok_15_009_a3 Numeric.ok_15_009_a2 Numeric.ok_15_009_a1
private theorem mean15_010 : tested data15 dataPacked15 false 10 = true :=
  numericM010 Numeric.ok_15_010_a4 Numeric.ok_15_010_a3 Numeric.ok_15_010_a2 Numeric.ok_15_010_a1
private theorem mean15_011 : tested data15 dataPacked15 false 11 = true :=
  numericM011 Numeric.ok_15_011_a4 Numeric.ok_15_011_a3 Numeric.ok_15_011_a2 Numeric.ok_15_011_a1
private theorem mean15_012 : tested data15 dataPacked15 false 12 = true :=
  numericM012 Numeric.ok_15_012_a4 Numeric.ok_15_012_a3 Numeric.ok_15_012_a2 Numeric.ok_15_012_a1
private theorem mean15_013 : tested data15 dataPacked15 false 13 = true :=
  numericM013 Numeric.ok_15_013_a4 Numeric.ok_15_013_a3 Numeric.ok_15_013_a2 Numeric.ok_15_013_a1
private theorem mean15_014 : tested data15 dataPacked15 false 14 = true :=
  numericM014 Numeric.ok_15_014_a4 Numeric.ok_15_014_a3 Numeric.ok_15_014_a2 Numeric.ok_15_014_a1
private theorem mean15_015 : tested data15 dataPacked15 false 15 = true :=
  numericM015 Numeric.ok_15_015_a4 Numeric.ok_15_015_a3 Numeric.ok_15_015_a2 Numeric.ok_15_015_a1

theorem spanM15V008 : Segment data15 dataPacked15 8 8 :=
  (join 8 4 4
  (join 8 2 2
  (join 8 1 1
  (single mean15_008)
  (single mean15_009))
  (join 10 1 1
  (single mean15_010)
  (single mean15_011)))
  (join 12 2 2
  (join 12 1 1
  (single mean15_012)
  (single mean15_013))
  (join 14 1 1
  (single mean15_014)
  (single mean15_015))))

private theorem mean15_056 : tested data15 dataPacked15 false 56 = true :=
  numericM056 Numeric.ok_15_056_a4 Numeric.ok_15_056_a3 Numeric.ok_15_056_a2 Numeric.ok_15_056_a1
private theorem mean15_057 : tested data15 dataPacked15 false 57 = true :=
  numericM057 Numeric.ok_15_057_a4 Numeric.ok_15_057_a3 Numeric.ok_15_057_a2 Numeric.ok_15_057_a1
private theorem mean15_058 : tested data15 dataPacked15 false 58 = true :=
  numericM058 Numeric.ok_15_058_a4 Numeric.ok_15_058_a3 Numeric.ok_15_058_a2 Numeric.ok_15_058_a1
private theorem mean15_059 : tested data15 dataPacked15 false 59 = true :=
  numericM059 Numeric.ok_15_059_a4 Numeric.ok_15_059_a3 Numeric.ok_15_059_a2 Numeric.ok_15_059_a1
private theorem mean15_060 : tested data15 dataPacked15 false 60 = true :=
  numericM060 Numeric.ok_15_060_a4 Numeric.ok_15_060_a3 Numeric.ok_15_060_a2 Numeric.ok_15_060_a1
private theorem mean15_061 : tested data15 dataPacked15 false 61 = true :=
  numericM061 Numeric.ok_15_061_a4 Numeric.ok_15_061_a3 Numeric.ok_15_061_a2 Numeric.ok_15_061_a1
private theorem mean15_062 : tested data15 dataPacked15 false 62 = true :=
  numericM062 Numeric.ok_15_062_a4 Numeric.ok_15_062_a3 Numeric.ok_15_062_a2 Numeric.ok_15_062_a1
private theorem mean15_063 : tested data15 dataPacked15 false 63 = true :=
  numericM063 Numeric.ok_15_063_a4 Numeric.ok_15_063_a3 Numeric.ok_15_063_a2 Numeric.ok_15_063_a1

theorem spanM15V056 : Segment data15 dataPacked15 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean15_056)
  (single mean15_057))
  (join 58 1 1
  (single mean15_058)
  (single mean15_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean15_060)
  (single mean15_061))
  (join 62 1 1
  (single mean15_062)
  (single mean15_063))))

private theorem mean15_064 : tested data15 dataPacked15 false 64 = true :=
  numericM064 Numeric.ok_15_064_a4 Numeric.ok_15_064_a3 Numeric.ok_15_064_a2 Numeric.ok_15_064_a1
private theorem mean15_065 : tested data15 dataPacked15 false 65 = true :=
  numericM065 Numeric.ok_15_065_a4 Numeric.ok_15_065_a3 Numeric.ok_15_065_a2 Numeric.ok_15_065_a1
private theorem mean15_066 : tested data15 dataPacked15 false 66 = true :=
  numericM066 Numeric.ok_15_066_a4 Numeric.ok_15_066_a3 Numeric.ok_15_066_a2 Numeric.ok_15_066_a1
private theorem mean15_067 : tested data15 dataPacked15 false 67 = true :=
  numericM067 Numeric.ok_15_067_a4 Numeric.ok_15_067_a3 Numeric.ok_15_067_a2 Numeric.ok_15_067_a1
private theorem mean15_068 : tested data15 dataPacked15 false 68 = true :=
  numericM068 Numeric.ok_15_068_a4 Numeric.ok_15_068_a3 Numeric.ok_15_068_a2 Numeric.ok_15_068_a1
private theorem mean15_069 : tested data15 dataPacked15 false 69 = true :=
  numericM069 Numeric.ok_15_069_a4 Numeric.ok_15_069_a3 Numeric.ok_15_069_a2 Numeric.ok_15_069_a1
private theorem mean15_070 : tested data15 dataPacked15 false 70 = true :=
  numericM070 Numeric.ok_15_070_a4 Numeric.ok_15_070_a3 Numeric.ok_15_070_a2 Numeric.ok_15_070_a1
private theorem mean15_071 : tested data15 dataPacked15 false 71 = true :=
  numericM071 Numeric.ok_15_071_a4 Numeric.ok_15_071_a3 Numeric.ok_15_071_a2 Numeric.ok_15_071_a1

theorem spanM15V064 : Segment data15 dataPacked15 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean15_064)
  (single mean15_065))
  (join 66 1 1
  (single mean15_066)
  (single mean15_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean15_068)
  (single mean15_069))
  (join 70 1 1
  (single mean15_070)
  (single mean15_071))))

private theorem mean15_080 : tested data15 dataPacked15 false 80 = true :=
  numericM080 Numeric.ok_15_080_a4 Numeric.ok_15_080_a3 Numeric.ok_15_080_a2 Numeric.ok_15_080_a1
private theorem mean15_081 : tested data15 dataPacked15 false 81 = true :=
  numericM081 Numeric.ok_15_081_a4 Numeric.ok_15_081_a3 Numeric.ok_15_081_a2 Numeric.ok_15_081_a1
private theorem mean15_082 : tested data15 dataPacked15 false 82 = true :=
  numericM082 Numeric.ok_15_082_a4 Numeric.ok_15_082_a3 Numeric.ok_15_082_a2 Numeric.ok_15_082_a1
private theorem mean15_083 : tested data15 dataPacked15 false 83 = true :=
  numericM083 Numeric.ok_15_083_a4 Numeric.ok_15_083_a3 Numeric.ok_15_083_a2 Numeric.ok_15_083_a1
private theorem mean15_084 : tested data15 dataPacked15 false 84 = true :=
  numericM084 Numeric.ok_15_084_a4 Numeric.ok_15_084_a3 Numeric.ok_15_084_a2 Numeric.ok_15_084_a1
private theorem mean15_085 : tested data15 dataPacked15 false 85 = true :=
  numericM085 Numeric.ok_15_085_a4 Numeric.ok_15_085_a3 Numeric.ok_15_085_a2 Numeric.ok_15_085_a1
private theorem mean15_086 : tested data15 dataPacked15 false 86 = true :=
  numericM086 Numeric.ok_15_086_a4 Numeric.ok_15_086_a3 Numeric.ok_15_086_a2 Numeric.ok_15_086_a1
private theorem mean15_087 : tested data15 dataPacked15 false 87 = true :=
  numericM087 Numeric.ok_15_087_a4 Numeric.ok_15_087_a3 Numeric.ok_15_087_a2 Numeric.ok_15_087_a1

theorem spanM15V080 : Segment data15 dataPacked15 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean15_080)
  (single mean15_081))
  (join 82 1 1
  (single mean15_082)
  (single mean15_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean15_084)
  (single mean15_085))
  (join 86 1 1
  (single mean15_086)
  (single mean15_087))))

private theorem mean15_088 : tested data15 dataPacked15 true 88 = true :=
  numericS088 Numeric.ok_15_088_a4 Numeric.ok_15_088_a5 Numeric.ok_15_088_a3 Numeric.ok_15_088_a2 Numeric.ok_15_088_a1
private theorem mean15_089 : tested data15 dataPacked15 true 89 = true :=
  numericS089 Numeric.ok_15_089_a4 Numeric.ok_15_089_a5 Numeric.ok_15_089_a3 Numeric.ok_15_089_a2 Numeric.ok_15_089_a1
private theorem mean15_090 : tested data15 dataPacked15 true 90 = true :=
  numericS090 Numeric.ok_15_090_a4 Numeric.ok_15_090_a5 Numeric.ok_15_090_a3 Numeric.ok_15_090_a2 Numeric.ok_15_090_a1
private theorem mean15_091 : tested data15 dataPacked15 true 91 = true :=
  numericS091 Numeric.ok_15_091_a4 Numeric.ok_15_091_a5 Numeric.ok_15_091_a3 Numeric.ok_15_091_a2 Numeric.ok_15_091_a1
private theorem mean15_092 : tested data15 dataPacked15 true 92 = true :=
  numericS092 Numeric.ok_15_092_a4 Numeric.ok_15_092_a5 Numeric.ok_15_092_a3 Numeric.ok_15_092_a2 Numeric.ok_15_092_a1
private theorem mean15_093 : tested data15 dataPacked15 true 93 = true :=
  numericS093 Numeric.ok_15_093_a4 Numeric.ok_15_093_a5 Numeric.ok_15_093_a3 Numeric.ok_15_093_a2 Numeric.ok_15_093_a1
private theorem mean15_094 : tested data15 dataPacked15 true 94 = true :=
  numericS094 Numeric.ok_15_094_a4 Numeric.ok_15_094_a5 Numeric.ok_15_094_a3 Numeric.ok_15_094_a2 Numeric.ok_15_094_a1
private theorem mean15_095 : tested data15 dataPacked15 true 95 = true :=
  numericS095 Numeric.ok_15_095_a4 Numeric.ok_15_095_a5 Numeric.ok_15_095_a3 Numeric.ok_15_095_a2 Numeric.ok_15_095_a1

theorem spanM15V088 : Segment data15 dataPacked15 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean15_088)
  (single mean15_089))
  (join 90 1 1
  (single mean15_090)
  (single mean15_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean15_092)
  (single mean15_093))
  (join 94 1 1
  (single mean15_094)
  (single mean15_095))))

private theorem mean15_096 : tested data15 dataPacked15 true 96 = true :=
  numericS096 Numeric.ok_15_096_a4 Numeric.ok_15_096_a5 Numeric.ok_15_096_a3 Numeric.ok_15_096_a2 Numeric.ok_15_096_a1
private theorem mean15_097 : tested data15 dataPacked15 true 97 = true :=
  numericS097 Numeric.ok_15_097_a4 Numeric.ok_15_097_a5 Numeric.ok_15_097_a3 Numeric.ok_15_097_a2 Numeric.ok_15_097_a1
private theorem mean15_098 : tested data15 dataPacked15 true 98 = true :=
  numericS098 Numeric.ok_15_098_a4 Numeric.ok_15_098_a5 Numeric.ok_15_098_a3 Numeric.ok_15_098_a2 Numeric.ok_15_098_a1
private theorem mean15_099 : tested data15 dataPacked15 true 99 = true :=
  numericS099 Numeric.ok_15_099_a4 Numeric.ok_15_099_a5 Numeric.ok_15_099_a3 Numeric.ok_15_099_a2 Numeric.ok_15_099_a1
private theorem mean15_100 : tested data15 dataPacked15 true 100 = true :=
  numericS100 Numeric.ok_15_100_a4 Numeric.ok_15_100_a5 Numeric.ok_15_100_a3 Numeric.ok_15_100_a2 Numeric.ok_15_100_b4 Numeric.ok_15_100_b3 Numeric.ok_15_100_b2
private theorem mean15_101 : tested data15 dataPacked15 true 101 = true :=
  numericS101 Numeric.ok_15_101_a4 Numeric.ok_15_101_a5 Numeric.ok_15_101_a3 Numeric.ok_15_101_a2 Numeric.ok_15_101_b4 Numeric.ok_15_101_b5 Numeric.ok_15_101_b3 Numeric.ok_15_101_b2
private theorem mean15_102 : tested data15 dataPacked15 true 102 = true :=
  numericS102 Numeric.ok_15_102_a4 Numeric.ok_15_102_a5 Numeric.ok_15_102_a3 Numeric.ok_15_102_a2 Numeric.ok_15_102_b4 Numeric.ok_15_102_b5 Numeric.ok_15_102_b3 Numeric.ok_15_102_b2
private theorem mean15_103 : tested data15 dataPacked15 true 103 = true :=
  numericS103 Numeric.ok_15_103_a4 Numeric.ok_15_103_a5 Numeric.ok_15_103_a3 Numeric.ok_15_103_a2 Numeric.ok_15_103_b4 Numeric.ok_15_103_b5 Numeric.ok_15_103_b3 Numeric.ok_15_103_b2

theorem spanM15V096 : Segment data15 dataPacked15 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean15_096)
  (single mean15_097))
  (join 98 1 1
  (single mean15_098)
  (single mean15_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean15_100)
  (single mean15_101))
  (join 102 1 1
  (single mean15_102)
  (single mean15_103))))

private theorem mean15_112 : tested data15 dataPacked15 false 112 = true :=
  numericM112 Numeric.ok_15_112_a4 Numeric.ok_15_112_a3 Numeric.ok_15_112_a2 Numeric.ok_15_112_b4 Numeric.ok_15_112_b3 Numeric.ok_15_112_b2
private theorem mean15_113 : tested data15 dataPacked15 false 113 = true :=
  numericM113 Numeric.ok_15_113_a4 Numeric.ok_15_113_a3 Numeric.ok_15_113_a2 Numeric.ok_15_113_b4 Numeric.ok_15_113_b3 Numeric.ok_15_113_b2
private theorem mean15_114 : tested data15 dataPacked15 false 114 = true :=
  numericM114 Numeric.ok_15_114_a4 Numeric.ok_15_114_a3 Numeric.ok_15_114_a2 Numeric.ok_15_114_b4 Numeric.ok_15_114_b3 Numeric.ok_15_114_b2
private theorem mean15_115 : tested data15 dataPacked15 false 115 = true :=
  numericM115 Numeric.ok_15_115_a4 Numeric.ok_15_115_a3 Numeric.ok_15_115_a2 Numeric.ok_15_115_b4 Numeric.ok_15_115_b3 Numeric.ok_15_115_b2
private theorem mean15_116 : tested data15 dataPacked15 false 116 = true :=
  numericM116 Numeric.ok_15_116_a4 Numeric.ok_15_116_a3 Numeric.ok_15_116_a2 Numeric.ok_15_116_b4 Numeric.ok_15_116_b3 Numeric.ok_15_116_b2
private theorem mean15_117 : tested data15 dataPacked15 false 117 = true :=
  numericM117 Numeric.ok_15_117_a4 Numeric.ok_15_117_a3 Numeric.ok_15_117_a2 Numeric.ok_15_117_b4 Numeric.ok_15_117_b3 Numeric.ok_15_117_b2
private theorem mean15_118 : tested data15 dataPacked15 false 118 = true :=
  numericM118 Numeric.ok_15_118_a4 Numeric.ok_15_118_a3 Numeric.ok_15_118_a2 Numeric.ok_15_118_b4 Numeric.ok_15_118_b3 Numeric.ok_15_118_b2
private theorem mean15_119 : tested data15 dataPacked15 false 119 = true :=
  numericM119 Numeric.ok_15_119_a4 Numeric.ok_15_119_a3 Numeric.ok_15_119_a2 Numeric.ok_15_119_b4 Numeric.ok_15_119_b3 Numeric.ok_15_119_b2

theorem spanM15V112 : Segment data15 dataPacked15 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean15_112)
  (single mean15_113))
  (join 114 1 1
  (single mean15_114)
  (single mean15_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean15_116)
  (single mean15_117))
  (join 118 1 1
  (single mean15_118)
  (single mean15_119))))


end Reservations.Exterior.CertKernel.Mixed
