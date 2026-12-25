import Reservations.MixVerify05
import Reservations.TestM080
import Reservations.NumericMix.M05V088

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean05_088 : tested data05 dataPacked05 false 88 = true :=
  numericM088 Numeric.ok_05_088_a4 Numeric.ok_05_088_a3 Numeric.ok_05_088_a2 Numeric.ok_05_088_a1
private theorem mean05_089 : tested data05 dataPacked05 false 89 = true :=
  numericM089 Numeric.ok_05_089_a4 Numeric.ok_05_089_a3 Numeric.ok_05_089_a2 Numeric.ok_05_089_a1
private theorem mean05_090 : tested data05 dataPacked05 false 90 = true :=
  numericM090 Numeric.ok_05_090_a4 Numeric.ok_05_090_a3 Numeric.ok_05_090_a2 Numeric.ok_05_090_a1
private theorem mean05_091 : tested data05 dataPacked05 false 91 = true :=
  numericM091 Numeric.ok_05_091_a4 Numeric.ok_05_091_a3 Numeric.ok_05_091_a2 Numeric.ok_05_091_a1
private theorem mean05_092 : tested data05 dataPacked05 false 92 = true :=
  numericM092 Numeric.ok_05_092_a4 Numeric.ok_05_092_a3 Numeric.ok_05_092_a2 Numeric.ok_05_092_a1
private theorem mean05_093 : tested data05 dataPacked05 false 93 = true :=
  numericM093 Numeric.ok_05_093_a4 Numeric.ok_05_093_a3 Numeric.ok_05_093_a2 Numeric.ok_05_093_a1
private theorem mean05_094 : tested data05 dataPacked05 false 94 = true :=
  numericM094 Numeric.ok_05_094_a4 Numeric.ok_05_094_a3 Numeric.ok_05_094_a2 Numeric.ok_05_094_a1
private theorem mean05_095 : tested data05 dataPacked05 false 95 = true :=
  numericM095 Numeric.ok_05_095_a4 Numeric.ok_05_095_a3 Numeric.ok_05_095_a2 Numeric.ok_05_095_a1

theorem spanM05V088 : Segment data05 dataPacked05 88 8 :=
  (join 88 4 4
  (join 88 2 2
  (join 88 1 1
  (single mean05_088)
  (single mean05_089))
  (join 90 1 1
  (single mean05_090)
  (single mean05_091)))
  (join 92 2 2
  (join 92 1 1
  (single mean05_092)
  (single mean05_093))
  (join 94 1 1
  (single mean05_094)
  (single mean05_095))))


end Reservations.Exterior.CertKernel.Mixed
