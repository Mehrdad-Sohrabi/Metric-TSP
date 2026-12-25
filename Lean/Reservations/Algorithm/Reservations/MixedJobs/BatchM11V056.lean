import Reservations.MixVerify11
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M11V056
import Reservations.NumericMix.M11V064
import Reservations.NumericMix.M11V096

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean11_056 : tested data11 dataPacked11 false 56 = true :=
  numericM056 Numeric.ok_11_056_a4 Numeric.ok_11_056_a3 Numeric.ok_11_056_a2 Numeric.ok_11_056_a1
private theorem mean11_057 : tested data11 dataPacked11 false 57 = true :=
  numericM057 Numeric.ok_11_057_a4 Numeric.ok_11_057_a3 Numeric.ok_11_057_a2 Numeric.ok_11_057_a1
private theorem mean11_058 : tested data11 dataPacked11 false 58 = true :=
  numericM058 Numeric.ok_11_058_a4 Numeric.ok_11_058_a3 Numeric.ok_11_058_a2 Numeric.ok_11_058_a1
private theorem mean11_059 : tested data11 dataPacked11 false 59 = true :=
  numericM059 Numeric.ok_11_059_a4 Numeric.ok_11_059_a3 Numeric.ok_11_059_a2 Numeric.ok_11_059_a1
private theorem mean11_060 : tested data11 dataPacked11 false 60 = true :=
  numericM060 Numeric.ok_11_060_a4 Numeric.ok_11_060_a3 Numeric.ok_11_060_a2 Numeric.ok_11_060_a1
private theorem mean11_061 : tested data11 dataPacked11 false 61 = true :=
  numericM061 Numeric.ok_11_061_a4 Numeric.ok_11_061_a3 Numeric.ok_11_061_a2 Numeric.ok_11_061_a1
private theorem mean11_062 : tested data11 dataPacked11 false 62 = true :=
  numericM062 Numeric.ok_11_062_a4 Numeric.ok_11_062_a3 Numeric.ok_11_062_a2 Numeric.ok_11_062_a1
private theorem mean11_063 : tested data11 dataPacked11 false 63 = true :=
  numericM063 Numeric.ok_11_063_a4 Numeric.ok_11_063_a3 Numeric.ok_11_063_a2 Numeric.ok_11_063_a1

theorem spanM11V056 : Segment data11 dataPacked11 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean11_056)
  (single mean11_057))
  (join 58 1 1
  (single mean11_058)
  (single mean11_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean11_060)
  (single mean11_061))
  (join 62 1 1
  (single mean11_062)
  (single mean11_063))))

private theorem mean11_064 : tested data11 dataPacked11 false 64 = true :=
  numericM064 Numeric.ok_11_064_a4 Numeric.ok_11_064_a3 Numeric.ok_11_064_a2 Numeric.ok_11_064_a1
private theorem mean11_065 : tested data11 dataPacked11 false 65 = true :=
  numericM065 Numeric.ok_11_065_a4 Numeric.ok_11_065_a3 Numeric.ok_11_065_a2 Numeric.ok_11_065_a1
private theorem mean11_066 : tested data11 dataPacked11 false 66 = true :=
  numericM066 Numeric.ok_11_066_a4 Numeric.ok_11_066_a3 Numeric.ok_11_066_a2 Numeric.ok_11_066_a1
private theorem mean11_067 : tested data11 dataPacked11 false 67 = true :=
  numericM067 Numeric.ok_11_067_a4 Numeric.ok_11_067_a3 Numeric.ok_11_067_a2 Numeric.ok_11_067_a1
private theorem mean11_068 : tested data11 dataPacked11 false 68 = true :=
  numericM068 Numeric.ok_11_068_a4 Numeric.ok_11_068_a3 Numeric.ok_11_068_a2 Numeric.ok_11_068_a1
private theorem mean11_069 : tested data11 dataPacked11 false 69 = true :=
  numericM069 Numeric.ok_11_069_a4 Numeric.ok_11_069_a3 Numeric.ok_11_069_a2 Numeric.ok_11_069_a1
private theorem mean11_070 : tested data11 dataPacked11 false 70 = true :=
  numericM070 Numeric.ok_11_070_a4 Numeric.ok_11_070_a3 Numeric.ok_11_070_a2 Numeric.ok_11_070_a1
private theorem mean11_071 : tested data11 dataPacked11 false 71 = true :=
  numericM071 Numeric.ok_11_071_a4 Numeric.ok_11_071_a3 Numeric.ok_11_071_a2 Numeric.ok_11_071_a1

theorem spanM11V064 : Segment data11 dataPacked11 64 8 :=
  (join 64 4 4
  (join 64 2 2
  (join 64 1 1
  (single mean11_064)
  (single mean11_065))
  (join 66 1 1
  (single mean11_066)
  (single mean11_067)))
  (join 68 2 2
  (join 68 1 1
  (single mean11_068)
  (single mean11_069))
  (join 70 1 1
  (single mean11_070)
  (single mean11_071))))

private theorem mean11_096 : tested data11 dataPacked11 false 96 = true :=
  numericM096 Numeric.ok_11_096_a4 Numeric.ok_11_096_a3 Numeric.ok_11_096_a2 Numeric.ok_11_096_a1
private theorem mean11_097 : tested data11 dataPacked11 false 97 = true :=
  numericM097 Numeric.ok_11_097_a4 Numeric.ok_11_097_a3 Numeric.ok_11_097_a2 Numeric.ok_11_097_a1
private theorem mean11_098 : tested data11 dataPacked11 false 98 = true :=
  numericM098 Numeric.ok_11_098_a4 Numeric.ok_11_098_a3 Numeric.ok_11_098_a2 Numeric.ok_11_098_a1
private theorem mean11_099 : tested data11 dataPacked11 false 99 = true :=
  numericM099 Numeric.ok_11_099_a4 Numeric.ok_11_099_a3 Numeric.ok_11_099_a2 Numeric.ok_11_099_a1
private theorem mean11_100 : tested data11 dataPacked11 false 100 = true :=
  numericM100 Numeric.ok_11_100_a4 Numeric.ok_11_100_a3 Numeric.ok_11_100_a2 Numeric.ok_11_100_b4 Numeric.ok_11_100_b3 Numeric.ok_11_100_b2
private theorem mean11_101 : tested data11 dataPacked11 false 101 = true :=
  numericM101 Numeric.ok_11_101_a4 Numeric.ok_11_101_a3 Numeric.ok_11_101_a2 Numeric.ok_11_101_b4 Numeric.ok_11_101_b3 Numeric.ok_11_101_b2
private theorem mean11_102 : tested data11 dataPacked11 false 102 = true :=
  numericM102 Numeric.ok_11_102_a4 Numeric.ok_11_102_a3 Numeric.ok_11_102_a2 Numeric.ok_11_102_b4 Numeric.ok_11_102_b3 Numeric.ok_11_102_b2
private theorem mean11_103 : tested data11 dataPacked11 false 103 = true :=
  numericM103 Numeric.ok_11_103_a4 Numeric.ok_11_103_a3 Numeric.ok_11_103_a2 Numeric.ok_11_103_b4 Numeric.ok_11_103_b3 Numeric.ok_11_103_b2

theorem spanM11V096 : Segment data11 dataPacked11 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean11_096)
  (single mean11_097))
  (join 98 1 1
  (single mean11_098)
  (single mean11_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean11_100)
  (single mean11_101))
  (join 102 1 1
  (single mean11_102)
  (single mean11_103))))


end Reservations.Exterior.CertKernel.Mixed
