import Reservations.MixVerify12
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M12V048
import Reservations.NumericMix.M12V056
import Reservations.NumericMix.M12V080
import Reservations.NumericMix.M12V088
import Reservations.NumericMix.M12V096

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean12_048 : tested data12 dataPacked12 false 48 = true :=
  numericM048 Numeric.ok_12_048_a4 Numeric.ok_12_048_a3 Numeric.ok_12_048_a2 Numeric.ok_12_048_a1
private theorem mean12_049 : tested data12 dataPacked12 false 49 = true :=
  numericM049 Numeric.ok_12_049_a4 Numeric.ok_12_049_a3 Numeric.ok_12_049_a2 Numeric.ok_12_049_a1
private theorem mean12_050 : tested data12 dataPacked12 false 50 = true :=
  numericM050 Numeric.ok_12_050_a4 Numeric.ok_12_050_a3 Numeric.ok_12_050_a2 Numeric.ok_12_050_a1
private theorem mean12_051 : tested data12 dataPacked12 false 51 = true :=
  numericM051 Numeric.ok_12_051_a4 Numeric.ok_12_051_a3 Numeric.ok_12_051_a2 Numeric.ok_12_051_a1
private theorem mean12_052 : tested data12 dataPacked12 false 52 = true :=
  numericM052 Numeric.ok_12_052_a4 Numeric.ok_12_052_a3 Numeric.ok_12_052_a2 Numeric.ok_12_052_a1
private theorem mean12_053 : tested data12 dataPacked12 false 53 = true :=
  numericM053 Numeric.ok_12_053_a4 Numeric.ok_12_053_a3 Numeric.ok_12_053_a2 Numeric.ok_12_053_a1
private theorem mean12_054 : tested data12 dataPacked12 false 54 = true :=
  numericM054 Numeric.ok_12_054_a4 Numeric.ok_12_054_a3 Numeric.ok_12_054_a2 Numeric.ok_12_054_a1
private theorem mean12_055 : tested data12 dataPacked12 false 55 = true :=
  numericM055 Numeric.ok_12_055_a4 Numeric.ok_12_055_a3 Numeric.ok_12_055_a2 Numeric.ok_12_055_a1

theorem spanM12V048 : Segment data12 dataPacked12 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean12_048)
  (single mean12_049))
  (join 50 1 1
  (single mean12_050)
  (single mean12_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean12_052)
  (single mean12_053))
  (join 54 1 1
  (single mean12_054)
  (single mean12_055))))

private theorem mean12_056 : tested data12 dataPacked12 false 56 = true :=
  numericM056 Numeric.ok_12_056_a4 Numeric.ok_12_056_a3 Numeric.ok_12_056_a2 Numeric.ok_12_056_a1
private theorem mean12_057 : tested data12 dataPacked12 false 57 = true :=
  numericM057 Numeric.ok_12_057_a4 Numeric.ok_12_057_a3 Numeric.ok_12_057_a2 Numeric.ok_12_057_a1
private theorem mean12_058 : tested data12 dataPacked12 false 58 = true :=
  numericM058 Numeric.ok_12_058_a4 Numeric.ok_12_058_a3 Numeric.ok_12_058_a2 Numeric.ok_12_058_a1
private theorem mean12_059 : tested data12 dataPacked12 false 59 = true :=
  numericM059 Numeric.ok_12_059_a4 Numeric.ok_12_059_a3 Numeric.ok_12_059_a2 Numeric.ok_12_059_a1
private theorem mean12_060 : tested data12 dataPacked12 false 60 = true :=
  numericM060 Numeric.ok_12_060_a4 Numeric.ok_12_060_a3 Numeric.ok_12_060_a2 Numeric.ok_12_060_a1
private theorem mean12_061 : tested data12 dataPacked12 false 61 = true :=
  numericM061 Numeric.ok_12_061_a4 Numeric.ok_12_061_a3 Numeric.ok_12_061_a2 Numeric.ok_12_061_a1
private theorem mean12_062 : tested data12 dataPacked12 false 62 = true :=
  numericM062 Numeric.ok_12_062_a4 Numeric.ok_12_062_a3 Numeric.ok_12_062_a2 Numeric.ok_12_062_a1
private theorem mean12_063 : tested data12 dataPacked12 false 63 = true :=
  numericM063 Numeric.ok_12_063_a4 Numeric.ok_12_063_a3 Numeric.ok_12_063_a2 Numeric.ok_12_063_a1

theorem spanM12V056 : Segment data12 dataPacked12 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean12_056)
  (single mean12_057))
  (join 58 1 1
  (single mean12_058)
  (single mean12_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean12_060)
  (single mean12_061))
  (join 62 1 1
  (single mean12_062)
  (single mean12_063))))

private theorem mean12_080 : tested data12 dataPacked12 false 80 = true :=
  numericM080 Numeric.ok_12_080_a4 Numeric.ok_12_080_a3 Numeric.ok_12_080_a2 Numeric.ok_12_080_a1
private theorem mean12_081 : tested data12 dataPacked12 false 81 = true :=
  numericM081 Numeric.ok_12_081_a4 Numeric.ok_12_081_a3 Numeric.ok_12_081_a2 Numeric.ok_12_081_a1
private theorem mean12_082 : tested data12 dataPacked12 false 82 = true :=
  numericM082 Numeric.ok_12_082_a4 Numeric.ok_12_082_a3 Numeric.ok_12_082_a2 Numeric.ok_12_082_a1
private theorem mean12_083 : tested data12 dataPacked12 false 83 = true :=
  numericM083 Numeric.ok_12_083_a4 Numeric.ok_12_083_a3 Numeric.ok_12_083_a2 Numeric.ok_12_083_a1
private theorem mean12_084 : tested data12 dataPacked12 false 84 = true :=
  numericM084 Numeric.ok_12_084_a4 Numeric.ok_12_084_a3 Numeric.ok_12_084_a2 Numeric.ok_12_084_a1
private theorem mean12_085 : tested data12 dataPacked12 false 85 = true :=
  numericM085 Numeric.ok_12_085_a4 Numeric.ok_12_085_a3 Numeric.ok_12_085_a2 Numeric.ok_12_085_a1
private theorem mean12_086 : tested data12 dataPacked12 false 86 = true :=
  numericM086 Numeric.ok_12_086_a4 Numeric.ok_12_086_a3 Numeric.ok_12_086_a2 Numeric.ok_12_086_a1
private theorem mean12_087 : tested data12 dataPacked12 false 87 = true :=
  numericM087 Numeric.ok_12_087_a4 Numeric.ok_12_087_a3 Numeric.ok_12_087_a2 Numeric.ok_12_087_a1

theorem spanM12V080 : Segment data12 dataPacked12 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean12_080)
  (single mean12_081))
  (join 82 1 1
  (single mean12_082)
  (single mean12_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean12_084)
  (single mean12_085))
  (join 86 1 1
  (single mean12_086)
  (single mean12_087))))

private theorem mean12_088 : tested data12 dataPacked12 false 88 = true :=
  numericM088 Numeric.ok_12_088_a4 Numeric.ok_12_088_a3 Numeric.ok_12_088_a2 Numeric.ok_12_088_a1
private theorem mean12_089 : tested data12 dataPacked12 false 89 = true :=
  numericM089 Numeric.ok_12_089_a4 Numeric.ok_12_089_a3 Numeric.ok_12_089_a2 Numeric.ok_12_089_a1
private theorem mean12_090 : tested data12 dataPacked12 false 90 = true :=
  numericM090 Numeric.ok_12_090_a4 Numeric.ok_12_090_a3 Numeric.ok_12_090_a2 Numeric.ok_12_090_a1
private theorem mean12_091 : tested data12 dataPacked12 false 91 = true :=
  numericM091 Numeric.ok_12_091_a4 Numeric.ok_12_091_a3 Numeric.ok_12_091_a2 Numeric.ok_12_091_a1
private theorem mean12_092 : tested data12 dataPacked12 false 92 = true :=
  numericM092 Numeric.ok_12_092_a4 Numeric.ok_12_092_a3 Numeric.ok_12_092_a2 Numeric.ok_12_092_a1
private theorem mean12_093 : tested data12 dataPacked12 false 93 = true :=
  numericM093 Numeric.ok_12_093_a4 Numeric.ok_12_093_a3 Numeric.ok_12_093_a2 Numeric.ok_12_093_a1
private theorem mean12_094 : tested data12 dataPacked12 false 94 = true :=
  numericM094 Numeric.ok_12_094_a4 Numeric.ok_12_094_a3 Numeric.ok_12_094_a2 Numeric.ok_12_094_a1
private theorem mean12_095 : tested data12 dataPacked12 false 95 = true :=
  numericM095 Numeric.ok_12_095_a4 Numeric.ok_12_095_a3 Numeric.ok_12_095_a2 Numeric.ok_12_095_a1

theorem spanM12V088 : Segment data12 dataPacked12 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean12_088)
  (single mean12_089))
  (join 90 1 1
  (single mean12_090)
  (single mean12_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean12_092)
  (single mean12_093))
  (join 94 1 1
  (single mean12_094)
  (single mean12_095))))

private theorem mean12_096 : tested data12 dataPacked12 false 96 = true :=
  numericM096 Numeric.ok_12_096_a4 Numeric.ok_12_096_a3 Numeric.ok_12_096_a2 Numeric.ok_12_096_a1
private theorem mean12_097 : tested data12 dataPacked12 false 97 = true :=
  numericM097 Numeric.ok_12_097_a4 Numeric.ok_12_097_a3 Numeric.ok_12_097_a2 Numeric.ok_12_097_a1
private theorem mean12_098 : tested data12 dataPacked12 false 98 = true :=
  numericM098 Numeric.ok_12_098_a4 Numeric.ok_12_098_a3 Numeric.ok_12_098_a2 Numeric.ok_12_098_a1
private theorem mean12_099 : tested data12 dataPacked12 false 99 = true :=
  numericM099 Numeric.ok_12_099_a4 Numeric.ok_12_099_a3 Numeric.ok_12_099_a2 Numeric.ok_12_099_a1
private theorem mean12_100 : tested data12 dataPacked12 false 100 = true :=
  numericM100 Numeric.ok_12_100_a4 Numeric.ok_12_100_a3 Numeric.ok_12_100_a2 Numeric.ok_12_100_b4 Numeric.ok_12_100_b3 Numeric.ok_12_100_b2
private theorem mean12_101 : tested data12 dataPacked12 false 101 = true :=
  numericM101 Numeric.ok_12_101_a4 Numeric.ok_12_101_a3 Numeric.ok_12_101_a2 Numeric.ok_12_101_b4 Numeric.ok_12_101_b3 Numeric.ok_12_101_b2
private theorem mean12_102 : tested data12 dataPacked12 false 102 = true :=
  numericM102 Numeric.ok_12_102_a4 Numeric.ok_12_102_a3 Numeric.ok_12_102_a2 Numeric.ok_12_102_b4 Numeric.ok_12_102_b3 Numeric.ok_12_102_b2
private theorem mean12_103 : tested data12 dataPacked12 false 103 = true :=
  numericM103 Numeric.ok_12_103_a4 Numeric.ok_12_103_a3 Numeric.ok_12_103_a2 Numeric.ok_12_103_b4 Numeric.ok_12_103_b3 Numeric.ok_12_103_b2

theorem spanM12V096 : Segment data12 dataPacked12 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean12_096)
  (single mean12_097))
  (join 98 1 1
  (single mean12_098)
  (single mean12_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean12_100)
  (single mean12_101))
  (join 102 1 1
  (single mean12_102)
  (single mean12_103))))


end Reservations.Exterior.CertKernel.Mixed
