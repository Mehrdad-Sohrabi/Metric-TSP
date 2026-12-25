import Reservations.MixVerify13
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M13V048
import Reservations.NumericMix.M13V056
import Reservations.NumericMix.M13V072
import Reservations.NumericMix.M13V080
import Reservations.NumericMix.M13V104

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean13_048 : tested data13 dataPacked13 false 48 = true :=
  numericM048 Numeric.ok_13_048_a4 Numeric.ok_13_048_a3 Numeric.ok_13_048_a2 Numeric.ok_13_048_a1
private theorem mean13_049 : tested data13 dataPacked13 false 49 = true :=
  numericM049 Numeric.ok_13_049_a4 Numeric.ok_13_049_a3 Numeric.ok_13_049_a2 Numeric.ok_13_049_a1
private theorem mean13_050 : tested data13 dataPacked13 false 50 = true :=
  numericM050 Numeric.ok_13_050_a4 Numeric.ok_13_050_a3 Numeric.ok_13_050_a2 Numeric.ok_13_050_a1
private theorem mean13_051 : tested data13 dataPacked13 false 51 = true :=
  numericM051 Numeric.ok_13_051_a4 Numeric.ok_13_051_a3 Numeric.ok_13_051_a2 Numeric.ok_13_051_a1
private theorem mean13_052 : tested data13 dataPacked13 false 52 = true :=
  numericM052 Numeric.ok_13_052_a4 Numeric.ok_13_052_a3 Numeric.ok_13_052_a2 Numeric.ok_13_052_a1
private theorem mean13_053 : tested data13 dataPacked13 false 53 = true :=
  numericM053 Numeric.ok_13_053_a4 Numeric.ok_13_053_a3 Numeric.ok_13_053_a2 Numeric.ok_13_053_a1
private theorem mean13_054 : tested data13 dataPacked13 false 54 = true :=
  numericM054 Numeric.ok_13_054_a4 Numeric.ok_13_054_a3 Numeric.ok_13_054_a2 Numeric.ok_13_054_a1
private theorem mean13_055 : tested data13 dataPacked13 false 55 = true :=
  numericM055 Numeric.ok_13_055_a4 Numeric.ok_13_055_a3 Numeric.ok_13_055_a2 Numeric.ok_13_055_a1

theorem spanM13V048 : Segment data13 dataPacked13 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean13_048)
  (single mean13_049))
  (join 50 1 1
  (single mean13_050)
  (single mean13_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean13_052)
  (single mean13_053))
  (join 54 1 1
  (single mean13_054)
  (single mean13_055))))

private theorem mean13_056 : tested data13 dataPacked13 false 56 = true :=
  numericM056 Numeric.ok_13_056_a4 Numeric.ok_13_056_a3 Numeric.ok_13_056_a2 Numeric.ok_13_056_a1
private theorem mean13_057 : tested data13 dataPacked13 false 57 = true :=
  numericM057 Numeric.ok_13_057_a4 Numeric.ok_13_057_a3 Numeric.ok_13_057_a2 Numeric.ok_13_057_a1
private theorem mean13_058 : tested data13 dataPacked13 false 58 = true :=
  numericM058 Numeric.ok_13_058_a4 Numeric.ok_13_058_a3 Numeric.ok_13_058_a2 Numeric.ok_13_058_a1
private theorem mean13_059 : tested data13 dataPacked13 false 59 = true :=
  numericM059 Numeric.ok_13_059_a4 Numeric.ok_13_059_a3 Numeric.ok_13_059_a2 Numeric.ok_13_059_a1
private theorem mean13_060 : tested data13 dataPacked13 false 60 = true :=
  numericM060 Numeric.ok_13_060_a4 Numeric.ok_13_060_a3 Numeric.ok_13_060_a2 Numeric.ok_13_060_a1
private theorem mean13_061 : tested data13 dataPacked13 false 61 = true :=
  numericM061 Numeric.ok_13_061_a4 Numeric.ok_13_061_a3 Numeric.ok_13_061_a2 Numeric.ok_13_061_a1
private theorem mean13_062 : tested data13 dataPacked13 false 62 = true :=
  numericM062 Numeric.ok_13_062_a4 Numeric.ok_13_062_a3 Numeric.ok_13_062_a2 Numeric.ok_13_062_a1
private theorem mean13_063 : tested data13 dataPacked13 false 63 = true :=
  numericM063 Numeric.ok_13_063_a4 Numeric.ok_13_063_a3 Numeric.ok_13_063_a2 Numeric.ok_13_063_a1

theorem spanM13V056 : Segment data13 dataPacked13 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean13_056)
  (single mean13_057))
  (join 58 1 1
  (single mean13_058)
  (single mean13_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean13_060)
  (single mean13_061))
  (join 62 1 1
  (single mean13_062)
  (single mean13_063))))

private theorem mean13_072 : tested data13 dataPacked13 false 72 = true :=
  numericM072 Numeric.ok_13_072_a4 Numeric.ok_13_072_a3 Numeric.ok_13_072_a2 Numeric.ok_13_072_a1
private theorem mean13_073 : tested data13 dataPacked13 false 73 = true :=
  numericM073 Numeric.ok_13_073_a4 Numeric.ok_13_073_a3 Numeric.ok_13_073_a2 Numeric.ok_13_073_a1
private theorem mean13_074 : tested data13 dataPacked13 false 74 = true :=
  numericM074 Numeric.ok_13_074_a4 Numeric.ok_13_074_a3 Numeric.ok_13_074_a2 Numeric.ok_13_074_a1
private theorem mean13_075 : tested data13 dataPacked13 false 75 = true :=
  numericM075 Numeric.ok_13_075_a4 Numeric.ok_13_075_a3 Numeric.ok_13_075_a2 Numeric.ok_13_075_a1
private theorem mean13_076 : tested data13 dataPacked13 false 76 = true :=
  numericM076 Numeric.ok_13_076_a4 Numeric.ok_13_076_a3 Numeric.ok_13_076_a2 Numeric.ok_13_076_a1
private theorem mean13_077 : tested data13 dataPacked13 false 77 = true :=
  numericM077 Numeric.ok_13_077_a4 Numeric.ok_13_077_a3 Numeric.ok_13_077_a2 Numeric.ok_13_077_a1
private theorem mean13_078 : tested data13 dataPacked13 false 78 = true :=
  numericM078 Numeric.ok_13_078_a4 Numeric.ok_13_078_a3 Numeric.ok_13_078_a2 Numeric.ok_13_078_a1
private theorem mean13_079 : tested data13 dataPacked13 false 79 = true :=
  numericM079 Numeric.ok_13_079_a4 Numeric.ok_13_079_a3 Numeric.ok_13_079_a2 Numeric.ok_13_079_a1

theorem spanM13V072 : Segment data13 dataPacked13 72 8 :=
  (join 72 4 4
  (join 72 2 2
  (join 72 1 1
  (single mean13_072)
  (single mean13_073))
  (join 74 1 1
  (single mean13_074)
  (single mean13_075)))
  (join 76 2 2
  (join 76 1 1
  (single mean13_076)
  (single mean13_077))
  (join 78 1 1
  (single mean13_078)
  (single mean13_079))))

private theorem mean13_080 : tested data13 dataPacked13 false 80 = true :=
  numericM080 Numeric.ok_13_080_a4 Numeric.ok_13_080_a3 Numeric.ok_13_080_a2 Numeric.ok_13_080_a1
private theorem mean13_081 : tested data13 dataPacked13 false 81 = true :=
  numericM081 Numeric.ok_13_081_a4 Numeric.ok_13_081_a3 Numeric.ok_13_081_a2 Numeric.ok_13_081_a1
private theorem mean13_082 : tested data13 dataPacked13 false 82 = true :=
  numericM082 Numeric.ok_13_082_a4 Numeric.ok_13_082_a3 Numeric.ok_13_082_a2 Numeric.ok_13_082_a1
private theorem mean13_083 : tested data13 dataPacked13 false 83 = true :=
  numericM083 Numeric.ok_13_083_a4 Numeric.ok_13_083_a3 Numeric.ok_13_083_a2 Numeric.ok_13_083_a1
private theorem mean13_084 : tested data13 dataPacked13 false 84 = true :=
  numericM084 Numeric.ok_13_084_a4 Numeric.ok_13_084_a3 Numeric.ok_13_084_a2 Numeric.ok_13_084_a1
private theorem mean13_085 : tested data13 dataPacked13 false 85 = true :=
  numericM085 Numeric.ok_13_085_a4 Numeric.ok_13_085_a3 Numeric.ok_13_085_a2 Numeric.ok_13_085_a1
private theorem mean13_086 : tested data13 dataPacked13 false 86 = true :=
  numericM086 Numeric.ok_13_086_a4 Numeric.ok_13_086_a3 Numeric.ok_13_086_a2 Numeric.ok_13_086_a1
private theorem mean13_087 : tested data13 dataPacked13 false 87 = true :=
  numericM087 Numeric.ok_13_087_a4 Numeric.ok_13_087_a3 Numeric.ok_13_087_a2 Numeric.ok_13_087_a1

theorem spanM13V080 : Segment data13 dataPacked13 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean13_080)
  (single mean13_081))
  (join 82 1 1
  (single mean13_082)
  (single mean13_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean13_084)
  (single mean13_085))
  (join 86 1 1
  (single mean13_086)
  (single mean13_087))))

private theorem mean13_104 : tested data13 dataPacked13 false 104 = true :=
  numericM104 Numeric.ok_13_104_a4 Numeric.ok_13_104_a3 Numeric.ok_13_104_a2 Numeric.ok_13_104_b4 Numeric.ok_13_104_b3 Numeric.ok_13_104_b2
private theorem mean13_105 : tested data13 dataPacked13 false 105 = true :=
  numericM105 Numeric.ok_13_105_a4 Numeric.ok_13_105_a3 Numeric.ok_13_105_a2 Numeric.ok_13_105_b4 Numeric.ok_13_105_b3 Numeric.ok_13_105_b2
private theorem mean13_106 : tested data13 dataPacked13 false 106 = true :=
  numericM106 Numeric.ok_13_106_a4 Numeric.ok_13_106_a3 Numeric.ok_13_106_a2 Numeric.ok_13_106_b4 Numeric.ok_13_106_b3 Numeric.ok_13_106_b2
private theorem mean13_107 : tested data13 dataPacked13 false 107 = true :=
  numericM107 Numeric.ok_13_107_a4 Numeric.ok_13_107_a3 Numeric.ok_13_107_a2 Numeric.ok_13_107_b4 Numeric.ok_13_107_b3 Numeric.ok_13_107_b2
private theorem mean13_108 : tested data13 dataPacked13 false 108 = true :=
  numericM108 Numeric.ok_13_108_a4 Numeric.ok_13_108_a3 Numeric.ok_13_108_a2 Numeric.ok_13_108_b4 Numeric.ok_13_108_b3 Numeric.ok_13_108_b2
private theorem mean13_109 : tested data13 dataPacked13 false 109 = true :=
  numericM109 Numeric.ok_13_109_a4 Numeric.ok_13_109_a3 Numeric.ok_13_109_a2 Numeric.ok_13_109_b4 Numeric.ok_13_109_b3 Numeric.ok_13_109_b2
private theorem mean13_110 : tested data13 dataPacked13 false 110 = true :=
  numericM110 Numeric.ok_13_110_a4 Numeric.ok_13_110_a3 Numeric.ok_13_110_a2 Numeric.ok_13_110_b4 Numeric.ok_13_110_b3 Numeric.ok_13_110_b2
private theorem mean13_111 : tested data13 dataPacked13 false 111 = true :=
  numericM111 Numeric.ok_13_111_a4 Numeric.ok_13_111_a3 Numeric.ok_13_111_a2 Numeric.ok_13_111_b4 Numeric.ok_13_111_b3 Numeric.ok_13_111_b2

theorem spanM13V104 : Segment data13 dataPacked13 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean13_104)
  (single mean13_105))
  (join 106 1 1
  (single mean13_106)
  (single mean13_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean13_108)
  (single mean13_109))
  (join 110 1 1
  (single mean13_110)
  (single mean13_111))))


end Reservations.Exterior.CertKernel.Mixed
