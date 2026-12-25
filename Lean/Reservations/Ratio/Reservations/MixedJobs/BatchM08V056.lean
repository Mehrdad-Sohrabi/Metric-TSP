import Reservations.MixVerify08
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M08V056
import Reservations.NumericMix.M08V064
import Reservations.NumericMix.M08V072
import Reservations.NumericMix.M08V080
import Reservations.NumericMix.M08V088
import Reservations.NumericMix.M08V096

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean08_056 : tested data08 dataPacked08 false 56 = true :=
  numericM056 Numeric.ok_08_056_a4 Numeric.ok_08_056_a3 Numeric.ok_08_056_a2 Numeric.ok_08_056_a1
private theorem mean08_057 : tested data08 dataPacked08 false 57 = true :=
  numericM057 Numeric.ok_08_057_a4 Numeric.ok_08_057_a3 Numeric.ok_08_057_a2 Numeric.ok_08_057_a1
private theorem mean08_058 : tested data08 dataPacked08 false 58 = true :=
  numericM058 Numeric.ok_08_058_a4 Numeric.ok_08_058_a3 Numeric.ok_08_058_a2 Numeric.ok_08_058_a1
private theorem mean08_059 : tested data08 dataPacked08 false 59 = true :=
  numericM059 Numeric.ok_08_059_a4 Numeric.ok_08_059_a3 Numeric.ok_08_059_a2 Numeric.ok_08_059_a1
private theorem mean08_060 : tested data08 dataPacked08 false 60 = true :=
  numericM060 Numeric.ok_08_060_a4 Numeric.ok_08_060_a3 Numeric.ok_08_060_a2 Numeric.ok_08_060_a1
private theorem mean08_061 : tested data08 dataPacked08 false 61 = true :=
  numericM061 Numeric.ok_08_061_a4 Numeric.ok_08_061_a3 Numeric.ok_08_061_a2 Numeric.ok_08_061_a1
private theorem mean08_062 : tested data08 dataPacked08 false 62 = true :=
  numericM062 Numeric.ok_08_062_a4 Numeric.ok_08_062_a3 Numeric.ok_08_062_a2 Numeric.ok_08_062_a1
private theorem mean08_063 : tested data08 dataPacked08 false 63 = true :=
  numericM063 Numeric.ok_08_063_a4 Numeric.ok_08_063_a3 Numeric.ok_08_063_a2 Numeric.ok_08_063_a1

theorem spanM08V056 : Segment data08 dataPacked08 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean08_056)
  (single mean08_057))
  (join 58 1 1
  (single mean08_058)
  (single mean08_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean08_060)
  (single mean08_061))
  (join 62 1 1
  (single mean08_062)
  (single mean08_063))))

private theorem mean08_064 : tested data08 dataPacked08 false 64 = true :=
  numericM064 Numeric.ok_08_064_a4 Numeric.ok_08_064_a3 Numeric.ok_08_064_a2 Numeric.ok_08_064_a1
private theorem mean08_065 : tested data08 dataPacked08 false 65 = true :=
  numericM065 Numeric.ok_08_065_a4 Numeric.ok_08_065_a3 Numeric.ok_08_065_a2 Numeric.ok_08_065_a1
private theorem mean08_066 : tested data08 dataPacked08 false 66 = true :=
  numericM066 Numeric.ok_08_066_a4 Numeric.ok_08_066_a3 Numeric.ok_08_066_a2 Numeric.ok_08_066_a1
private theorem mean08_067 : tested data08 dataPacked08 false 67 = true :=
  numericM067 Numeric.ok_08_067_a4 Numeric.ok_08_067_a3 Numeric.ok_08_067_a2 Numeric.ok_08_067_a1
private theorem mean08_068 : tested data08 dataPacked08 false 68 = true :=
  numericM068 Numeric.ok_08_068_a4 Numeric.ok_08_068_a3 Numeric.ok_08_068_a2 Numeric.ok_08_068_a1
private theorem mean08_069 : tested data08 dataPacked08 false 69 = true :=
  numericM069 Numeric.ok_08_069_a4 Numeric.ok_08_069_a3 Numeric.ok_08_069_a2 Numeric.ok_08_069_a1
private theorem mean08_070 : tested data08 dataPacked08 false 70 = true :=
  numericM070 Numeric.ok_08_070_a4 Numeric.ok_08_070_a3 Numeric.ok_08_070_a2 Numeric.ok_08_070_a1
private theorem mean08_071 : tested data08 dataPacked08 false 71 = true :=
  numericM071 Numeric.ok_08_071_a4 Numeric.ok_08_071_a3 Numeric.ok_08_071_a2 Numeric.ok_08_071_a1

theorem spanM08V064 : Segment data08 dataPacked08 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean08_064)
  (single mean08_065))
  (join 66 1 1
  (single mean08_066)
  (single mean08_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean08_068)
  (single mean08_069))
  (join 70 1 1
  (single mean08_070)
  (single mean08_071))))

private theorem mean08_072 : tested data08 dataPacked08 false 72 = true :=
  numericM072 Numeric.ok_08_072_a4 Numeric.ok_08_072_a3 Numeric.ok_08_072_a2 Numeric.ok_08_072_a1
private theorem mean08_073 : tested data08 dataPacked08 false 73 = true :=
  numericM073 Numeric.ok_08_073_a4 Numeric.ok_08_073_a3 Numeric.ok_08_073_a2 Numeric.ok_08_073_a1
private theorem mean08_074 : tested data08 dataPacked08 false 74 = true :=
  numericM074 Numeric.ok_08_074_a4 Numeric.ok_08_074_a3 Numeric.ok_08_074_a2 Numeric.ok_08_074_a1
private theorem mean08_075 : tested data08 dataPacked08 false 75 = true :=
  numericM075 Numeric.ok_08_075_a4 Numeric.ok_08_075_a3 Numeric.ok_08_075_a2 Numeric.ok_08_075_a1
private theorem mean08_076 : tested data08 dataPacked08 false 76 = true :=
  numericM076 Numeric.ok_08_076_a4 Numeric.ok_08_076_a3 Numeric.ok_08_076_a2 Numeric.ok_08_076_a1
private theorem mean08_077 : tested data08 dataPacked08 false 77 = true :=
  numericM077 Numeric.ok_08_077_a4 Numeric.ok_08_077_a3 Numeric.ok_08_077_a2 Numeric.ok_08_077_a1
private theorem mean08_078 : tested data08 dataPacked08 false 78 = true :=
  numericM078 Numeric.ok_08_078_a4 Numeric.ok_08_078_a3 Numeric.ok_08_078_a2 Numeric.ok_08_078_a1
private theorem mean08_079 : tested data08 dataPacked08 false 79 = true :=
  numericM079 Numeric.ok_08_079_a4 Numeric.ok_08_079_a3 Numeric.ok_08_079_a2 Numeric.ok_08_079_a1

theorem spanM08V072 : Segment data08 dataPacked08 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean08_072)
  (single mean08_073))
  (join 74 1 1
  (single mean08_074)
  (single mean08_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean08_076)
  (single mean08_077))
  (join 78 1 1
  (single mean08_078)
  (single mean08_079))))

private theorem mean08_080 : tested data08 dataPacked08 false 80 = true :=
  numericM080 Numeric.ok_08_080_a4 Numeric.ok_08_080_a3 Numeric.ok_08_080_a2 Numeric.ok_08_080_a1
private theorem mean08_081 : tested data08 dataPacked08 false 81 = true :=
  numericM081 Numeric.ok_08_081_a4 Numeric.ok_08_081_a3 Numeric.ok_08_081_a2 Numeric.ok_08_081_a1
private theorem mean08_082 : tested data08 dataPacked08 false 82 = true :=
  numericM082 Numeric.ok_08_082_a4 Numeric.ok_08_082_a3 Numeric.ok_08_082_a2 Numeric.ok_08_082_a1
private theorem mean08_083 : tested data08 dataPacked08 false 83 = true :=
  numericM083 Numeric.ok_08_083_a4 Numeric.ok_08_083_a3 Numeric.ok_08_083_a2 Numeric.ok_08_083_a1
private theorem mean08_084 : tested data08 dataPacked08 false 84 = true :=
  numericM084 Numeric.ok_08_084_a4 Numeric.ok_08_084_a3 Numeric.ok_08_084_a2 Numeric.ok_08_084_a1
private theorem mean08_085 : tested data08 dataPacked08 false 85 = true :=
  numericM085 Numeric.ok_08_085_a4 Numeric.ok_08_085_a3 Numeric.ok_08_085_a2 Numeric.ok_08_085_a1
private theorem mean08_086 : tested data08 dataPacked08 false 86 = true :=
  numericM086 Numeric.ok_08_086_a4 Numeric.ok_08_086_a3 Numeric.ok_08_086_a2 Numeric.ok_08_086_a1
private theorem mean08_087 : tested data08 dataPacked08 false 87 = true :=
  numericM087 Numeric.ok_08_087_a4 Numeric.ok_08_087_a3 Numeric.ok_08_087_a2 Numeric.ok_08_087_a1

theorem spanM08V080 : Segment data08 dataPacked08 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean08_080)
  (single mean08_081))
  (join 82 1 1
  (single mean08_082)
  (single mean08_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean08_084)
  (single mean08_085))
  (join 86 1 1
  (single mean08_086)
  (single mean08_087))))

private theorem mean08_088 : tested data08 dataPacked08 false 88 = true :=
  numericM088 Numeric.ok_08_088_a4 Numeric.ok_08_088_a3 Numeric.ok_08_088_a2 Numeric.ok_08_088_a1
private theorem mean08_089 : tested data08 dataPacked08 false 89 = true :=
  numericM089 Numeric.ok_08_089_a4 Numeric.ok_08_089_a3 Numeric.ok_08_089_a2 Numeric.ok_08_089_a1
private theorem mean08_090 : tested data08 dataPacked08 false 90 = true :=
  numericM090 Numeric.ok_08_090_a4 Numeric.ok_08_090_a3 Numeric.ok_08_090_a2 Numeric.ok_08_090_a1
private theorem mean08_091 : tested data08 dataPacked08 false 91 = true :=
  numericM091 Numeric.ok_08_091_a4 Numeric.ok_08_091_a3 Numeric.ok_08_091_a2 Numeric.ok_08_091_a1
private theorem mean08_092 : tested data08 dataPacked08 false 92 = true :=
  numericM092 Numeric.ok_08_092_a4 Numeric.ok_08_092_a3 Numeric.ok_08_092_a2 Numeric.ok_08_092_a1
private theorem mean08_093 : tested data08 dataPacked08 false 93 = true :=
  numericM093 Numeric.ok_08_093_a4 Numeric.ok_08_093_a3 Numeric.ok_08_093_a2 Numeric.ok_08_093_a1
private theorem mean08_094 : tested data08 dataPacked08 false 94 = true :=
  numericM094 Numeric.ok_08_094_a4 Numeric.ok_08_094_a3 Numeric.ok_08_094_a2 Numeric.ok_08_094_a1
private theorem mean08_095 : tested data08 dataPacked08 false 95 = true :=
  numericM095 Numeric.ok_08_095_a4 Numeric.ok_08_095_a3 Numeric.ok_08_095_a2 Numeric.ok_08_095_a1

theorem spanM08V088 : Segment data08 dataPacked08 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean08_088)
  (single mean08_089))
  (join 90 1 1
  (single mean08_090)
  (single mean08_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean08_092)
  (single mean08_093))
  (join 94 1 1
  (single mean08_094)
  (single mean08_095))))

private theorem mean08_096 : tested data08 dataPacked08 false 96 = true :=
  numericM096 Numeric.ok_08_096_a4 Numeric.ok_08_096_a3 Numeric.ok_08_096_a2 Numeric.ok_08_096_a1
private theorem mean08_097 : tested data08 dataPacked08 false 97 = true :=
  numericM097 Numeric.ok_08_097_a4 Numeric.ok_08_097_a3 Numeric.ok_08_097_a2 Numeric.ok_08_097_a1
private theorem mean08_098 : tested data08 dataPacked08 false 98 = true :=
  numericM098 Numeric.ok_08_098_a4 Numeric.ok_08_098_a3 Numeric.ok_08_098_a2 Numeric.ok_08_098_a1
private theorem mean08_099 : tested data08 dataPacked08 false 99 = true :=
  numericM099 Numeric.ok_08_099_a4 Numeric.ok_08_099_a3 Numeric.ok_08_099_a2 Numeric.ok_08_099_a1
private theorem mean08_100 : tested data08 dataPacked08 false 100 = true :=
  numericM100 Numeric.ok_08_100_a4 Numeric.ok_08_100_a3 Numeric.ok_08_100_a2 Numeric.ok_08_100_b4 Numeric.ok_08_100_b3 Numeric.ok_08_100_b2
private theorem mean08_101 : tested data08 dataPacked08 false 101 = true :=
  numericM101 Numeric.ok_08_101_a4 Numeric.ok_08_101_a3 Numeric.ok_08_101_a2 Numeric.ok_08_101_b4 Numeric.ok_08_101_b3 Numeric.ok_08_101_b2
private theorem mean08_102 : tested data08 dataPacked08 false 102 = true :=
  numericM102 Numeric.ok_08_102_a4 Numeric.ok_08_102_a3 Numeric.ok_08_102_a2 Numeric.ok_08_102_b4 Numeric.ok_08_102_b3 Numeric.ok_08_102_b2
private theorem mean08_103 : tested data08 dataPacked08 false 103 = true :=
  numericM103 Numeric.ok_08_103_a4 Numeric.ok_08_103_a3 Numeric.ok_08_103_a2 Numeric.ok_08_103_b4 Numeric.ok_08_103_b3 Numeric.ok_08_103_b2

theorem spanM08V096 : Segment data08 dataPacked08 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean08_096)
  (single mean08_097))
  (join 98 1 1
  (single mean08_098)
  (single mean08_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean08_100)
  (single mean08_101))
  (join 102 1 1
  (single mean08_102)
  (single mean08_103))))


end Reservations.Exterior.CertKernel.Mixed
