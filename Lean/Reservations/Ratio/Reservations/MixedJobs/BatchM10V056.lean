import Reservations.MixVerify10
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M10V056
import Reservations.NumericMix.M10V064
import Reservations.NumericMix.M10V096

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean10_056 : tested data10 dataPacked10 false 56 = true :=
  numericM056 Numeric.ok_10_056_a4 Numeric.ok_10_056_a3 Numeric.ok_10_056_a2 Numeric.ok_10_056_a1
private theorem mean10_057 : tested data10 dataPacked10 false 57 = true :=
  numericM057 Numeric.ok_10_057_a4 Numeric.ok_10_057_a3 Numeric.ok_10_057_a2 Numeric.ok_10_057_a1
private theorem mean10_058 : tested data10 dataPacked10 false 58 = true :=
  numericM058 Numeric.ok_10_058_a4 Numeric.ok_10_058_a3 Numeric.ok_10_058_a2 Numeric.ok_10_058_a1
private theorem mean10_059 : tested data10 dataPacked10 false 59 = true :=
  numericM059 Numeric.ok_10_059_a4 Numeric.ok_10_059_a3 Numeric.ok_10_059_a2 Numeric.ok_10_059_a1
private theorem mean10_060 : tested data10 dataPacked10 false 60 = true :=
  numericM060 Numeric.ok_10_060_a4 Numeric.ok_10_060_a3 Numeric.ok_10_060_a2 Numeric.ok_10_060_a1
private theorem mean10_061 : tested data10 dataPacked10 false 61 = true :=
  numericM061 Numeric.ok_10_061_a4 Numeric.ok_10_061_a3 Numeric.ok_10_061_a2 Numeric.ok_10_061_a1
private theorem mean10_062 : tested data10 dataPacked10 false 62 = true :=
  numericM062 Numeric.ok_10_062_a4 Numeric.ok_10_062_a3 Numeric.ok_10_062_a2 Numeric.ok_10_062_a1
private theorem mean10_063 : tested data10 dataPacked10 false 63 = true :=
  numericM063 Numeric.ok_10_063_a4 Numeric.ok_10_063_a3 Numeric.ok_10_063_a2 Numeric.ok_10_063_a1

theorem spanM10V056 : Segment data10 dataPacked10 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean10_056)
  (single mean10_057))
  (join 58 1 1
  (single mean10_058)
  (single mean10_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean10_060)
  (single mean10_061))
  (join 62 1 1
  (single mean10_062)
  (single mean10_063))))

private theorem mean10_064 : tested data10 dataPacked10 false 64 = true :=
  numericM064 Numeric.ok_10_064_a4 Numeric.ok_10_064_a3 Numeric.ok_10_064_a2 Numeric.ok_10_064_a1
private theorem mean10_065 : tested data10 dataPacked10 false 65 = true :=
  numericM065 Numeric.ok_10_065_a4 Numeric.ok_10_065_a3 Numeric.ok_10_065_a2 Numeric.ok_10_065_a1
private theorem mean10_066 : tested data10 dataPacked10 false 66 = true :=
  numericM066 Numeric.ok_10_066_a4 Numeric.ok_10_066_a3 Numeric.ok_10_066_a2 Numeric.ok_10_066_a1
private theorem mean10_067 : tested data10 dataPacked10 false 67 = true :=
  numericM067 Numeric.ok_10_067_a4 Numeric.ok_10_067_a3 Numeric.ok_10_067_a2 Numeric.ok_10_067_a1
private theorem mean10_068 : tested data10 dataPacked10 false 68 = true :=
  numericM068 Numeric.ok_10_068_a4 Numeric.ok_10_068_a3 Numeric.ok_10_068_a2 Numeric.ok_10_068_a1
private theorem mean10_069 : tested data10 dataPacked10 false 69 = true :=
  numericM069 Numeric.ok_10_069_a4 Numeric.ok_10_069_a3 Numeric.ok_10_069_a2 Numeric.ok_10_069_a1
private theorem mean10_070 : tested data10 dataPacked10 false 70 = true :=
  numericM070 Numeric.ok_10_070_a4 Numeric.ok_10_070_a3 Numeric.ok_10_070_a2 Numeric.ok_10_070_a1
private theorem mean10_071 : tested data10 dataPacked10 false 71 = true :=
  numericM071 Numeric.ok_10_071_a4 Numeric.ok_10_071_a3 Numeric.ok_10_071_a2 Numeric.ok_10_071_a1

theorem spanM10V064 : Segment data10 dataPacked10 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean10_064)
  (single mean10_065))
  (join 66 1 1
  (single mean10_066)
  (single mean10_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean10_068)
  (single mean10_069))
  (join 70 1 1
  (single mean10_070)
  (single mean10_071))))

private theorem mean10_096 : tested data10 dataPacked10 false 96 = true :=
  numericM096 Numeric.ok_10_096_a4 Numeric.ok_10_096_a3 Numeric.ok_10_096_a2 Numeric.ok_10_096_a1
private theorem mean10_097 : tested data10 dataPacked10 false 97 = true :=
  numericM097 Numeric.ok_10_097_a4 Numeric.ok_10_097_a3 Numeric.ok_10_097_a2 Numeric.ok_10_097_a1
private theorem mean10_098 : tested data10 dataPacked10 false 98 = true :=
  numericM098 Numeric.ok_10_098_a4 Numeric.ok_10_098_a3 Numeric.ok_10_098_a2 Numeric.ok_10_098_a1
private theorem mean10_099 : tested data10 dataPacked10 false 99 = true :=
  numericM099 Numeric.ok_10_099_a4 Numeric.ok_10_099_a3 Numeric.ok_10_099_a2 Numeric.ok_10_099_a1
private theorem mean10_100 : tested data10 dataPacked10 false 100 = true :=
  numericM100 Numeric.ok_10_100_a4 Numeric.ok_10_100_a3 Numeric.ok_10_100_a2 Numeric.ok_10_100_b4 Numeric.ok_10_100_b3 Numeric.ok_10_100_b2
private theorem mean10_101 : tested data10 dataPacked10 false 101 = true :=
  numericM101 Numeric.ok_10_101_a4 Numeric.ok_10_101_a3 Numeric.ok_10_101_a2 Numeric.ok_10_101_b4 Numeric.ok_10_101_b3 Numeric.ok_10_101_b2
private theorem mean10_102 : tested data10 dataPacked10 false 102 = true :=
  numericM102 Numeric.ok_10_102_a4 Numeric.ok_10_102_a3 Numeric.ok_10_102_a2 Numeric.ok_10_102_b4 Numeric.ok_10_102_b3 Numeric.ok_10_102_b2
private theorem mean10_103 : tested data10 dataPacked10 false 103 = true :=
  numericM103 Numeric.ok_10_103_a4 Numeric.ok_10_103_a3 Numeric.ok_10_103_a2 Numeric.ok_10_103_b4 Numeric.ok_10_103_b3 Numeric.ok_10_103_b2

theorem spanM10V096 : Segment data10 dataPacked10 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean10_096)
  (single mean10_097))
  (join 98 1 1
  (single mean10_098)
  (single mean10_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean10_100)
  (single mean10_101))
  (join 102 1 1
  (single mean10_102)
  (single mean10_103))))


end Reservations.Exterior.CertKernel.Mixed
