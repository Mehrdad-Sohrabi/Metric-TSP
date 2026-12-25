import Reservations.MixVerify06
import Reservations.TestM080
import Reservations.NumericMix.M06V080
import Reservations.NumericMix.M06V088

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean06_080 : tested data06 dataPacked06 false 80 = true :=
  numericM080 Numeric.ok_06_080_a4 Numeric.ok_06_080_a3 Numeric.ok_06_080_a2 Numeric.ok_06_080_a1
private theorem mean06_081 : tested data06 dataPacked06 false 81 = true :=
  numericM081 Numeric.ok_06_081_a4 Numeric.ok_06_081_a3 Numeric.ok_06_081_a2 Numeric.ok_06_081_a1
private theorem mean06_082 : tested data06 dataPacked06 false 82 = true :=
  numericM082 Numeric.ok_06_082_a4 Numeric.ok_06_082_a3 Numeric.ok_06_082_a2 Numeric.ok_06_082_a1
private theorem mean06_083 : tested data06 dataPacked06 false 83 = true :=
  numericM083 Numeric.ok_06_083_a4 Numeric.ok_06_083_a3 Numeric.ok_06_083_a2 Numeric.ok_06_083_a1
private theorem mean06_084 : tested data06 dataPacked06 false 84 = true :=
  numericM084 Numeric.ok_06_084_a4 Numeric.ok_06_084_a3 Numeric.ok_06_084_a2 Numeric.ok_06_084_a1
private theorem mean06_085 : tested data06 dataPacked06 false 85 = true :=
  numericM085 Numeric.ok_06_085_a4 Numeric.ok_06_085_a3 Numeric.ok_06_085_a2 Numeric.ok_06_085_a1
private theorem mean06_086 : tested data06 dataPacked06 false 86 = true :=
  numericM086 Numeric.ok_06_086_a4 Numeric.ok_06_086_a3 Numeric.ok_06_086_a2 Numeric.ok_06_086_a1
private theorem mean06_087 : tested data06 dataPacked06 false 87 = true :=
  numericM087 Numeric.ok_06_087_a4 Numeric.ok_06_087_a3 Numeric.ok_06_087_a2 Numeric.ok_06_087_a1

theorem spanM06V080 : Segment data06 dataPacked06 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean06_080)
  (single mean06_081))
  (join 82 1 1
  (single mean06_082)
  (single mean06_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean06_084)
  (single mean06_085))
  (join 86 1 1
  (single mean06_086)
  (single mean06_087))))

private theorem mean06_088 : tested data06 dataPacked06 false 88 = true :=
  numericM088 Numeric.ok_06_088_a4 Numeric.ok_06_088_a3 Numeric.ok_06_088_a2 Numeric.ok_06_088_a1
private theorem mean06_089 : tested data06 dataPacked06 false 89 = true :=
  numericM089 Numeric.ok_06_089_a4 Numeric.ok_06_089_a3 Numeric.ok_06_089_a2 Numeric.ok_06_089_a1
private theorem mean06_090 : tested data06 dataPacked06 false 90 = true :=
  numericM090 Numeric.ok_06_090_a4 Numeric.ok_06_090_a3 Numeric.ok_06_090_a2 Numeric.ok_06_090_a1
private theorem mean06_091 : tested data06 dataPacked06 false 91 = true :=
  numericM091 Numeric.ok_06_091_a4 Numeric.ok_06_091_a3 Numeric.ok_06_091_a2 Numeric.ok_06_091_a1
private theorem mean06_092 : tested data06 dataPacked06 false 92 = true :=
  numericM092 Numeric.ok_06_092_a4 Numeric.ok_06_092_a3 Numeric.ok_06_092_a2 Numeric.ok_06_092_a1
private theorem mean06_093 : tested data06 dataPacked06 false 93 = true :=
  numericM093 Numeric.ok_06_093_a4 Numeric.ok_06_093_a3 Numeric.ok_06_093_a2 Numeric.ok_06_093_a1
private theorem mean06_094 : tested data06 dataPacked06 false 94 = true :=
  numericM094 Numeric.ok_06_094_a4 Numeric.ok_06_094_a3 Numeric.ok_06_094_a2 Numeric.ok_06_094_a1
private theorem mean06_095 : tested data06 dataPacked06 false 95 = true :=
  numericM095 Numeric.ok_06_095_a4 Numeric.ok_06_095_a3 Numeric.ok_06_095_a2 Numeric.ok_06_095_a1

theorem spanM06V088 : Segment data06 dataPacked06 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean06_088)
  (single mean06_089))
  (join 90 1 1
  (single mean06_090)
  (single mean06_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean06_092)
  (single mean06_093))
  (join 94 1 1
  (single mean06_094)
  (single mean06_095))))


end Reservations.Exterior.CertKernel.Mixed
