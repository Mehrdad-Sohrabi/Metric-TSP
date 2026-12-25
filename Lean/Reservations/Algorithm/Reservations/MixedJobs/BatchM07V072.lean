import Reservations.MixVerify07
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M07V072
import Reservations.NumericMix.M07V080
import Reservations.NumericMix.M07V088
import Reservations.NumericMix.M07V096

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean07_072 : tested data07 dataPacked07 false 72 = true :=
  numericM072 Numeric.ok_07_072_a4 Numeric.ok_07_072_a3 Numeric.ok_07_072_a2 Numeric.ok_07_072_a1
private theorem mean07_073 : tested data07 dataPacked07 false 73 = true :=
  numericM073 Numeric.ok_07_073_a4 Numeric.ok_07_073_a3 Numeric.ok_07_073_a2 Numeric.ok_07_073_a1
private theorem mean07_074 : tested data07 dataPacked07 false 74 = true :=
  numericM074 Numeric.ok_07_074_a4 Numeric.ok_07_074_a3 Numeric.ok_07_074_a2 Numeric.ok_07_074_a1
private theorem mean07_075 : tested data07 dataPacked07 false 75 = true :=
  numericM075 Numeric.ok_07_075_a4 Numeric.ok_07_075_a3 Numeric.ok_07_075_a2 Numeric.ok_07_075_a1
private theorem mean07_076 : tested data07 dataPacked07 false 76 = true :=
  numericM076 Numeric.ok_07_076_a4 Numeric.ok_07_076_a3 Numeric.ok_07_076_a2 Numeric.ok_07_076_a1
private theorem mean07_077 : tested data07 dataPacked07 false 77 = true :=
  numericM077 Numeric.ok_07_077_a4 Numeric.ok_07_077_a3 Numeric.ok_07_077_a2 Numeric.ok_07_077_a1
private theorem mean07_078 : tested data07 dataPacked07 false 78 = true :=
  numericM078 Numeric.ok_07_078_a4 Numeric.ok_07_078_a3 Numeric.ok_07_078_a2 Numeric.ok_07_078_a1
private theorem mean07_079 : tested data07 dataPacked07 false 79 = true :=
  numericM079 Numeric.ok_07_079_a4 Numeric.ok_07_079_a3 Numeric.ok_07_079_a2 Numeric.ok_07_079_a1

theorem spanM07V072 : Segment data07 dataPacked07 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean07_072)
  (single mean07_073))
  (join 74 1 1
  (single mean07_074)
  (single mean07_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean07_076)
  (single mean07_077))
  (join 78 1 1
  (single mean07_078)
  (single mean07_079))))

private theorem mean07_080 : tested data07 dataPacked07 false 80 = true :=
  numericM080 Numeric.ok_07_080_a4 Numeric.ok_07_080_a3 Numeric.ok_07_080_a2 Numeric.ok_07_080_a1
private theorem mean07_081 : tested data07 dataPacked07 false 81 = true :=
  numericM081 Numeric.ok_07_081_a4 Numeric.ok_07_081_a3 Numeric.ok_07_081_a2 Numeric.ok_07_081_a1
private theorem mean07_082 : tested data07 dataPacked07 false 82 = true :=
  numericM082 Numeric.ok_07_082_a4 Numeric.ok_07_082_a3 Numeric.ok_07_082_a2 Numeric.ok_07_082_a1
private theorem mean07_083 : tested data07 dataPacked07 false 83 = true :=
  numericM083 Numeric.ok_07_083_a4 Numeric.ok_07_083_a3 Numeric.ok_07_083_a2 Numeric.ok_07_083_a1
private theorem mean07_084 : tested data07 dataPacked07 false 84 = true :=
  numericM084 Numeric.ok_07_084_a4 Numeric.ok_07_084_a3 Numeric.ok_07_084_a2 Numeric.ok_07_084_a1
private theorem mean07_085 : tested data07 dataPacked07 false 85 = true :=
  numericM085 Numeric.ok_07_085_a4 Numeric.ok_07_085_a3 Numeric.ok_07_085_a2 Numeric.ok_07_085_a1
private theorem mean07_086 : tested data07 dataPacked07 false 86 = true :=
  numericM086 Numeric.ok_07_086_a4 Numeric.ok_07_086_a3 Numeric.ok_07_086_a2 Numeric.ok_07_086_a1
private theorem mean07_087 : tested data07 dataPacked07 false 87 = true :=
  numericM087 Numeric.ok_07_087_a4 Numeric.ok_07_087_a3 Numeric.ok_07_087_a2 Numeric.ok_07_087_a1

theorem spanM07V080 : Segment data07 dataPacked07 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean07_080)
  (single mean07_081))
  (join 82 1 1
  (single mean07_082)
  (single mean07_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean07_084)
  (single mean07_085))
  (join 86 1 1
  (single mean07_086)
  (single mean07_087))))

private theorem mean07_088 : tested data07 dataPacked07 false 88 = true :=
  numericM088 Numeric.ok_07_088_a4 Numeric.ok_07_088_a3 Numeric.ok_07_088_a2 Numeric.ok_07_088_a1
private theorem mean07_089 : tested data07 dataPacked07 false 89 = true :=
  numericM089 Numeric.ok_07_089_a4 Numeric.ok_07_089_a3 Numeric.ok_07_089_a2 Numeric.ok_07_089_a1
private theorem mean07_090 : tested data07 dataPacked07 false 90 = true :=
  numericM090 Numeric.ok_07_090_a4 Numeric.ok_07_090_a3 Numeric.ok_07_090_a2 Numeric.ok_07_090_a1
private theorem mean07_091 : tested data07 dataPacked07 false 91 = true :=
  numericM091 Numeric.ok_07_091_a4 Numeric.ok_07_091_a3 Numeric.ok_07_091_a2 Numeric.ok_07_091_a1
private theorem mean07_092 : tested data07 dataPacked07 false 92 = true :=
  numericM092 Numeric.ok_07_092_a4 Numeric.ok_07_092_a3 Numeric.ok_07_092_a2 Numeric.ok_07_092_a1
private theorem mean07_093 : tested data07 dataPacked07 false 93 = true :=
  numericM093 Numeric.ok_07_093_a4 Numeric.ok_07_093_a3 Numeric.ok_07_093_a2 Numeric.ok_07_093_a1
private theorem mean07_094 : tested data07 dataPacked07 false 94 = true :=
  numericM094 Numeric.ok_07_094_a4 Numeric.ok_07_094_a3 Numeric.ok_07_094_a2 Numeric.ok_07_094_a1
private theorem mean07_095 : tested data07 dataPacked07 false 95 = true :=
  numericM095 Numeric.ok_07_095_a4 Numeric.ok_07_095_a3 Numeric.ok_07_095_a2 Numeric.ok_07_095_a1

theorem spanM07V088 : Segment data07 dataPacked07 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean07_088)
  (single mean07_089))
  (join 90 1 1
  (single mean07_090)
  (single mean07_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean07_092)
  (single mean07_093))
  (join 94 1 1
  (single mean07_094)
  (single mean07_095))))

private theorem mean07_096 : tested data07 dataPacked07 false 96 = true :=
  numericM096 Numeric.ok_07_096_a4 Numeric.ok_07_096_a3 Numeric.ok_07_096_a2 Numeric.ok_07_096_a1
private theorem mean07_097 : tested data07 dataPacked07 false 97 = true :=
  numericM097 Numeric.ok_07_097_a4 Numeric.ok_07_097_a3 Numeric.ok_07_097_a2 Numeric.ok_07_097_a1
private theorem mean07_098 : tested data07 dataPacked07 false 98 = true :=
  numericM098 Numeric.ok_07_098_a4 Numeric.ok_07_098_a3 Numeric.ok_07_098_a2 Numeric.ok_07_098_a1
private theorem mean07_099 : tested data07 dataPacked07 false 99 = true :=
  numericM099 Numeric.ok_07_099_a4 Numeric.ok_07_099_a3 Numeric.ok_07_099_a2 Numeric.ok_07_099_a1
private theorem mean07_100 : tested data07 dataPacked07 false 100 = true :=
  numericM100 Numeric.ok_07_100_a4 Numeric.ok_07_100_a3 Numeric.ok_07_100_a2 Numeric.ok_07_100_b4 Numeric.ok_07_100_b3 Numeric.ok_07_100_b2
private theorem mean07_101 : tested data07 dataPacked07 false 101 = true :=
  numericM101 Numeric.ok_07_101_a4 Numeric.ok_07_101_a3 Numeric.ok_07_101_a2 Numeric.ok_07_101_b4 Numeric.ok_07_101_b3 Numeric.ok_07_101_b2
private theorem mean07_102 : tested data07 dataPacked07 false 102 = true :=
  numericM102 Numeric.ok_07_102_a4 Numeric.ok_07_102_a3 Numeric.ok_07_102_a2 Numeric.ok_07_102_b4 Numeric.ok_07_102_b3 Numeric.ok_07_102_b2
private theorem mean07_103 : tested data07 dataPacked07 false 103 = true :=
  numericM103 Numeric.ok_07_103_a4 Numeric.ok_07_103_a3 Numeric.ok_07_103_a2 Numeric.ok_07_103_b4 Numeric.ok_07_103_b3 Numeric.ok_07_103_b2

theorem spanM07V096 : Segment data07 dataPacked07 96 8 :=
  (join 96 4 4
  (join 96 2 2
  (join 96 1 1
  (single mean07_096)
  (single mean07_097))
  (join 98 1 1
  (single mean07_098)
  (single mean07_099)))
  (join 100 2 2
  (join 100 1 1
  (single mean07_100)
  (single mean07_101))
  (join 102 1 1
  (single mean07_102)
  (single mean07_103))))


end Reservations.Exterior.CertKernel.Mixed
