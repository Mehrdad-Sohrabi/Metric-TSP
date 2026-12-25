import Reservations.MixVerify14
import Reservations.TestM000
import Reservations.TestM080
import Reservations.NumericMix.M14V032
import Reservations.NumericMix.M14V040
import Reservations.NumericMix.M14V048
import Reservations.NumericMix.M14V056
import Reservations.NumericMix.M14V080
import Reservations.NumericMix.M14V104
import Reservations.NumericMix.M14V112
import Reservations.NumericMix.M14V120
import Reservations.NumericMix.M14V128

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

private theorem mean14_032 : tested data14 dataPacked14 false 32 = true :=
  numericM032 Numeric.ok_14_032_a4 Numeric.ok_14_032_a3 Numeric.ok_14_032_a2 Numeric.ok_14_032_a1
private theorem mean14_033 : tested data14 dataPacked14 false 33 = true :=
  numericM033 Numeric.ok_14_033_a4 Numeric.ok_14_033_a3 Numeric.ok_14_033_a2 Numeric.ok_14_033_a1
private theorem mean14_034 : tested data14 dataPacked14 false 34 = true :=
  numericM034 Numeric.ok_14_034_a4 Numeric.ok_14_034_a3 Numeric.ok_14_034_a2 Numeric.ok_14_034_a1
private theorem mean14_035 : tested data14 dataPacked14 false 35 = true :=
  numericM035 Numeric.ok_14_035_a4 Numeric.ok_14_035_a3 Numeric.ok_14_035_a2 Numeric.ok_14_035_a1
private theorem mean14_036 : tested data14 dataPacked14 false 36 = true :=
  numericM036 Numeric.ok_14_036_a4 Numeric.ok_14_036_a3 Numeric.ok_14_036_a2 Numeric.ok_14_036_a1
private theorem mean14_037 : tested data14 dataPacked14 false 37 = true :=
  numericM037 Numeric.ok_14_037_a4 Numeric.ok_14_037_a3 Numeric.ok_14_037_a2 Numeric.ok_14_037_a1
private theorem mean14_038 : tested data14 dataPacked14 false 38 = true :=
  numericM038 Numeric.ok_14_038_a4 Numeric.ok_14_038_a3 Numeric.ok_14_038_a2 Numeric.ok_14_038_a1
private theorem mean14_039 : tested data14 dataPacked14 false 39 = true :=
  numericM039 Numeric.ok_14_039_a4 Numeric.ok_14_039_a3 Numeric.ok_14_039_a2 Numeric.ok_14_039_a1

theorem spanM14V032 : Segment data14 dataPacked14 32 8 :=
  (join 32 4 4
  (join 32 2 2
  (join 32 1 1
  (single mean14_032)
  (single mean14_033))
  (join 34 1 1
  (single mean14_034)
  (single mean14_035)))
  (join 36 2 2
  (join 36 1 1
  (single mean14_036)
  (single mean14_037))
  (join 38 1 1
  (single mean14_038)
  (single mean14_039))))

private theorem mean14_040 : tested data14 dataPacked14 false 40 = true :=
  numericM040 Numeric.ok_14_040_a4 Numeric.ok_14_040_a3 Numeric.ok_14_040_a2 Numeric.ok_14_040_a1
private theorem mean14_041 : tested data14 dataPacked14 false 41 = true :=
  numericM041 Numeric.ok_14_041_a4 Numeric.ok_14_041_a3 Numeric.ok_14_041_a2 Numeric.ok_14_041_a1
private theorem mean14_042 : tested data14 dataPacked14 false 42 = true :=
  numericM042 Numeric.ok_14_042_a4 Numeric.ok_14_042_a3 Numeric.ok_14_042_a2 Numeric.ok_14_042_a1
private theorem mean14_043 : tested data14 dataPacked14 false 43 = true :=
  numericM043 Numeric.ok_14_043_a4 Numeric.ok_14_043_a3 Numeric.ok_14_043_a2 Numeric.ok_14_043_a1
private theorem mean14_044 : tested data14 dataPacked14 false 44 = true :=
  numericM044 Numeric.ok_14_044_a4 Numeric.ok_14_044_a3 Numeric.ok_14_044_a2 Numeric.ok_14_044_a1
private theorem mean14_045 : tested data14 dataPacked14 false 45 = true :=
  numericM045 Numeric.ok_14_045_a4 Numeric.ok_14_045_a3 Numeric.ok_14_045_a2 Numeric.ok_14_045_a1
private theorem mean14_046 : tested data14 dataPacked14 false 46 = true :=
  numericM046 Numeric.ok_14_046_a4 Numeric.ok_14_046_a3 Numeric.ok_14_046_a2 Numeric.ok_14_046_a1
private theorem mean14_047 : tested data14 dataPacked14 false 47 = true :=
  numericM047 Numeric.ok_14_047_a4 Numeric.ok_14_047_a3 Numeric.ok_14_047_a2 Numeric.ok_14_047_a1

theorem spanM14V040 : Segment data14 dataPacked14 40 8 :=
  (join 40 4 4
  (join 40 2 2
  (join 40 1 1
  (single mean14_040)
  (single mean14_041))
  (join 42 1 1
  (single mean14_042)
  (single mean14_043)))
  (join 44 2 2
  (join 44 1 1
  (single mean14_044)
  (single mean14_045))
  (join 46 1 1
  (single mean14_046)
  (single mean14_047))))

private theorem mean14_048 : tested data14 dataPacked14 false 48 = true :=
  numericM048 Numeric.ok_14_048_a4 Numeric.ok_14_048_a3 Numeric.ok_14_048_a2 Numeric.ok_14_048_a1
private theorem mean14_049 : tested data14 dataPacked14 false 49 = true :=
  numericM049 Numeric.ok_14_049_a4 Numeric.ok_14_049_a3 Numeric.ok_14_049_a2 Numeric.ok_14_049_a1
private theorem mean14_050 : tested data14 dataPacked14 false 50 = true :=
  numericM050 Numeric.ok_14_050_a4 Numeric.ok_14_050_a3 Numeric.ok_14_050_a2 Numeric.ok_14_050_a1
private theorem mean14_051 : tested data14 dataPacked14 false 51 = true :=
  numericM051 Numeric.ok_14_051_a4 Numeric.ok_14_051_a3 Numeric.ok_14_051_a2 Numeric.ok_14_051_a1
private theorem mean14_052 : tested data14 dataPacked14 false 52 = true :=
  numericM052 Numeric.ok_14_052_a4 Numeric.ok_14_052_a3 Numeric.ok_14_052_a2 Numeric.ok_14_052_a1
private theorem mean14_053 : tested data14 dataPacked14 false 53 = true :=
  numericM053 Numeric.ok_14_053_a4 Numeric.ok_14_053_a3 Numeric.ok_14_053_a2 Numeric.ok_14_053_a1
private theorem mean14_054 : tested data14 dataPacked14 false 54 = true :=
  numericM054 Numeric.ok_14_054_a4 Numeric.ok_14_054_a3 Numeric.ok_14_054_a2 Numeric.ok_14_054_a1
private theorem mean14_055 : tested data14 dataPacked14 false 55 = true :=
  numericM055 Numeric.ok_14_055_a4 Numeric.ok_14_055_a3 Numeric.ok_14_055_a2 Numeric.ok_14_055_a1

theorem spanM14V048 : Segment data14 dataPacked14 48 8 :=
  (join 48 4 4
  (join 48 2 2
  (join 48 1 1
  (single mean14_048)
  (single mean14_049))
  (join 50 1 1
  (single mean14_050)
  (single mean14_051)))
  (join 52 2 2
  (join 52 1 1
  (single mean14_052)
  (single mean14_053))
  (join 54 1 1
  (single mean14_054)
  (single mean14_055))))

private theorem mean14_056 : tested data14 dataPacked14 false 56 = true :=
  numericM056 Numeric.ok_14_056_a4 Numeric.ok_14_056_a3 Numeric.ok_14_056_a2 Numeric.ok_14_056_a1
private theorem mean14_057 : tested data14 dataPacked14 false 57 = true :=
  numericM057 Numeric.ok_14_057_a4 Numeric.ok_14_057_a3 Numeric.ok_14_057_a2 Numeric.ok_14_057_a1
private theorem mean14_058 : tested data14 dataPacked14 false 58 = true :=
  numericM058 Numeric.ok_14_058_a4 Numeric.ok_14_058_a3 Numeric.ok_14_058_a2 Numeric.ok_14_058_a1
private theorem mean14_059 : tested data14 dataPacked14 false 59 = true :=
  numericM059 Numeric.ok_14_059_a4 Numeric.ok_14_059_a3 Numeric.ok_14_059_a2 Numeric.ok_14_059_a1
private theorem mean14_060 : tested data14 dataPacked14 false 60 = true :=
  numericM060 Numeric.ok_14_060_a4 Numeric.ok_14_060_a3 Numeric.ok_14_060_a2 Numeric.ok_14_060_a1
private theorem mean14_061 : tested data14 dataPacked14 false 61 = true :=
  numericM061 Numeric.ok_14_061_a4 Numeric.ok_14_061_a3 Numeric.ok_14_061_a2 Numeric.ok_14_061_a1
private theorem mean14_062 : tested data14 dataPacked14 false 62 = true :=
  numericM062 Numeric.ok_14_062_a4 Numeric.ok_14_062_a3 Numeric.ok_14_062_a2 Numeric.ok_14_062_a1
private theorem mean14_063 : tested data14 dataPacked14 false 63 = true :=
  numericM063 Numeric.ok_14_063_a4 Numeric.ok_14_063_a3 Numeric.ok_14_063_a2 Numeric.ok_14_063_a1

theorem spanM14V056 : Segment data14 dataPacked14 56 8 :=
  (join 56 4 4
  (join 56 2 2
  (join 56 1 1
  (single mean14_056)
  (single mean14_057))
  (join 58 1 1
  (single mean14_058)
  (single mean14_059)))
  (join 60 2 2
  (join 60 1 1
  (single mean14_060)
  (single mean14_061))
  (join 62 1 1
  (single mean14_062)
  (single mean14_063))))

private theorem mean14_080 : tested data14 dataPacked14 false 80 = true :=
  numericM080 Numeric.ok_14_080_a4 Numeric.ok_14_080_a3 Numeric.ok_14_080_a2 Numeric.ok_14_080_a1
private theorem mean14_081 : tested data14 dataPacked14 false 81 = true :=
  numericM081 Numeric.ok_14_081_a4 Numeric.ok_14_081_a3 Numeric.ok_14_081_a2 Numeric.ok_14_081_a1
private theorem mean14_082 : tested data14 dataPacked14 false 82 = true :=
  numericM082 Numeric.ok_14_082_a4 Numeric.ok_14_082_a3 Numeric.ok_14_082_a2 Numeric.ok_14_082_a1
private theorem mean14_083 : tested data14 dataPacked14 false 83 = true :=
  numericM083 Numeric.ok_14_083_a4 Numeric.ok_14_083_a3 Numeric.ok_14_083_a2 Numeric.ok_14_083_a1
private theorem mean14_084 : tested data14 dataPacked14 false 84 = true :=
  numericM084 Numeric.ok_14_084_a4 Numeric.ok_14_084_a3 Numeric.ok_14_084_a2 Numeric.ok_14_084_a1
private theorem mean14_085 : tested data14 dataPacked14 false 85 = true :=
  numericM085 Numeric.ok_14_085_a4 Numeric.ok_14_085_a3 Numeric.ok_14_085_a2 Numeric.ok_14_085_a1
private theorem mean14_086 : tested data14 dataPacked14 false 86 = true :=
  numericM086 Numeric.ok_14_086_a4 Numeric.ok_14_086_a3 Numeric.ok_14_086_a2 Numeric.ok_14_086_a1
private theorem mean14_087 : tested data14 dataPacked14 false 87 = true :=
  numericM087 Numeric.ok_14_087_a4 Numeric.ok_14_087_a3 Numeric.ok_14_087_a2 Numeric.ok_14_087_a1

theorem spanM14V080 : Segment data14 dataPacked14 80 8 :=
  (join 80 4 4
  (join 80 2 2
  (join 80 1 1
  (single mean14_080)
  (single mean14_081))
  (join 82 1 1
  (single mean14_082)
  (single mean14_083)))
  (join 84 2 2
  (join 84 1 1
  (single mean14_084)
  (single mean14_085))
  (join 86 1 1
  (single mean14_086)
  (single mean14_087))))

private theorem mean14_104 : tested data14 dataPacked14 false 104 = true :=
  numericM104 Numeric.ok_14_104_a4 Numeric.ok_14_104_a3 Numeric.ok_14_104_a2 Numeric.ok_14_104_b4 Numeric.ok_14_104_b3 Numeric.ok_14_104_b2
private theorem mean14_105 : tested data14 dataPacked14 false 105 = true :=
  numericM105 Numeric.ok_14_105_a4 Numeric.ok_14_105_a3 Numeric.ok_14_105_a2 Numeric.ok_14_105_b4 Numeric.ok_14_105_b3 Numeric.ok_14_105_b2
private theorem mean14_106 : tested data14 dataPacked14 false 106 = true :=
  numericM106 Numeric.ok_14_106_a4 Numeric.ok_14_106_a3 Numeric.ok_14_106_a2 Numeric.ok_14_106_b4 Numeric.ok_14_106_b3 Numeric.ok_14_106_b2
private theorem mean14_107 : tested data14 dataPacked14 false 107 = true :=
  numericM107 Numeric.ok_14_107_a4 Numeric.ok_14_107_a3 Numeric.ok_14_107_a2 Numeric.ok_14_107_b4 Numeric.ok_14_107_b3 Numeric.ok_14_107_b2
private theorem mean14_108 : tested data14 dataPacked14 false 108 = true :=
  numericM108 Numeric.ok_14_108_a4 Numeric.ok_14_108_a3 Numeric.ok_14_108_a2 Numeric.ok_14_108_b4 Numeric.ok_14_108_b3 Numeric.ok_14_108_b2
private theorem mean14_109 : tested data14 dataPacked14 false 109 = true :=
  numericM109 Numeric.ok_14_109_a4 Numeric.ok_14_109_a3 Numeric.ok_14_109_a2 Numeric.ok_14_109_b4 Numeric.ok_14_109_b3 Numeric.ok_14_109_b2
private theorem mean14_110 : tested data14 dataPacked14 false 110 = true :=
  numericM110 Numeric.ok_14_110_a4 Numeric.ok_14_110_a3 Numeric.ok_14_110_a2 Numeric.ok_14_110_b4 Numeric.ok_14_110_b3 Numeric.ok_14_110_b2
private theorem mean14_111 : tested data14 dataPacked14 false 111 = true :=
  numericM111 Numeric.ok_14_111_a4 Numeric.ok_14_111_a3 Numeric.ok_14_111_a2 Numeric.ok_14_111_b4 Numeric.ok_14_111_b3 Numeric.ok_14_111_b2

theorem spanM14V104 : Segment data14 dataPacked14 104 8 :=
  (join 104 4 4
  (join 104 2 2
  (join 104 1 1
  (single mean14_104)
  (single mean14_105))
  (join 106 1 1
  (single mean14_106)
  (single mean14_107)))
  (join 108 2 2
  (join 108 1 1
  (single mean14_108)
  (single mean14_109))
  (join 110 1 1
  (single mean14_110)
  (single mean14_111))))

private theorem mean14_112 : tested data14 dataPacked14 false 112 = true :=
  numericM112 Numeric.ok_14_112_a4 Numeric.ok_14_112_a3 Numeric.ok_14_112_a2 Numeric.ok_14_112_b4 Numeric.ok_14_112_b3 Numeric.ok_14_112_b2
private theorem mean14_113 : tested data14 dataPacked14 false 113 = true :=
  numericM113 Numeric.ok_14_113_a4 Numeric.ok_14_113_a3 Numeric.ok_14_113_a2 Numeric.ok_14_113_b4 Numeric.ok_14_113_b3 Numeric.ok_14_113_b2
private theorem mean14_114 : tested data14 dataPacked14 false 114 = true :=
  numericM114 Numeric.ok_14_114_a4 Numeric.ok_14_114_a3 Numeric.ok_14_114_a2 Numeric.ok_14_114_b4 Numeric.ok_14_114_b3 Numeric.ok_14_114_b2
private theorem mean14_115 : tested data14 dataPacked14 false 115 = true :=
  numericM115 Numeric.ok_14_115_a4 Numeric.ok_14_115_a3 Numeric.ok_14_115_a2 Numeric.ok_14_115_b4 Numeric.ok_14_115_b3 Numeric.ok_14_115_b2
private theorem mean14_116 : tested data14 dataPacked14 false 116 = true :=
  numericM116 Numeric.ok_14_116_a4 Numeric.ok_14_116_a3 Numeric.ok_14_116_a2 Numeric.ok_14_116_b4 Numeric.ok_14_116_b3 Numeric.ok_14_116_b2
private theorem mean14_117 : tested data14 dataPacked14 false 117 = true :=
  numericM117 Numeric.ok_14_117_a4 Numeric.ok_14_117_a3 Numeric.ok_14_117_a2 Numeric.ok_14_117_b4 Numeric.ok_14_117_b3 Numeric.ok_14_117_b2
private theorem mean14_118 : tested data14 dataPacked14 false 118 = true :=
  numericM118 Numeric.ok_14_118_a4 Numeric.ok_14_118_a3 Numeric.ok_14_118_a2 Numeric.ok_14_118_b4 Numeric.ok_14_118_b3 Numeric.ok_14_118_b2
private theorem mean14_119 : tested data14 dataPacked14 false 119 = true :=
  numericM119 Numeric.ok_14_119_a4 Numeric.ok_14_119_a3 Numeric.ok_14_119_a2 Numeric.ok_14_119_b4 Numeric.ok_14_119_b3 Numeric.ok_14_119_b2

theorem spanM14V112 : Segment data14 dataPacked14 112 8 :=
  (join 112 4 4
  (join 112 2 2
  (join 112 1 1
  (single mean14_112)
  (single mean14_113))
  (join 114 1 1
  (single mean14_114)
  (single mean14_115)))
  (join 116 2 2
  (join 116 1 1
  (single mean14_116)
  (single mean14_117))
  (join 118 1 1
  (single mean14_118)
  (single mean14_119))))

private theorem mean14_120 : tested data14 dataPacked14 false 120 = true :=
  numericM120 Numeric.ok_14_120_a4 Numeric.ok_14_120_a3 Numeric.ok_14_120_a2 Numeric.ok_14_120_b4 Numeric.ok_14_120_b3 Numeric.ok_14_120_b2
private theorem mean14_121 : tested data14 dataPacked14 false 121 = true :=
  numericM121 Numeric.ok_14_121_a4 Numeric.ok_14_121_a3 Numeric.ok_14_121_a2 Numeric.ok_14_121_b4 Numeric.ok_14_121_b3 Numeric.ok_14_121_b2
private theorem mean14_122 : tested data14 dataPacked14 false 122 = true :=
  numericM122 Numeric.ok_14_122_a4 Numeric.ok_14_122_a3 Numeric.ok_14_122_a2 Numeric.ok_14_122_b4 Numeric.ok_14_122_b3 Numeric.ok_14_122_b2
private theorem mean14_123 : tested data14 dataPacked14 false 123 = true :=
  numericM123 Numeric.ok_14_123_a4 Numeric.ok_14_123_a3 Numeric.ok_14_123_a2 Numeric.ok_14_123_b4 Numeric.ok_14_123_b3 Numeric.ok_14_123_b2
private theorem mean14_124 : tested data14 dataPacked14 false 124 = true :=
  numericM124 Numeric.ok_14_124_a4 Numeric.ok_14_124_a3 Numeric.ok_14_124_a2 Numeric.ok_14_124_b4 Numeric.ok_14_124_b3 Numeric.ok_14_124_b2
private theorem mean14_125 : tested data14 dataPacked14 false 125 = true :=
  numericM125 Numeric.ok_14_125_a4 Numeric.ok_14_125_a3 Numeric.ok_14_125_a2 Numeric.ok_14_125_b4 Numeric.ok_14_125_b3 Numeric.ok_14_125_b2
private theorem mean14_126 : tested data14 dataPacked14 false 126 = true :=
  numericM126 Numeric.ok_14_126_a4 Numeric.ok_14_126_a3 Numeric.ok_14_126_a2 Numeric.ok_14_126_b4 Numeric.ok_14_126_b3 Numeric.ok_14_126_b2
private theorem mean14_127 : tested data14 dataPacked14 false 127 = true :=
  numericM127 Numeric.ok_14_127_a4 Numeric.ok_14_127_a3 Numeric.ok_14_127_a2 Numeric.ok_14_127_b4 Numeric.ok_14_127_b3 Numeric.ok_14_127_b2

theorem spanM14V120 : Segment data14 dataPacked14 120 8 :=
  (join 120 4 4
  (join 120 2 2
  (join 120 1 1
  (single mean14_120)
  (single mean14_121))
  (join 122 1 1
  (single mean14_122)
  (single mean14_123)))
  (join 124 2 2
  (join 124 1 1
  (single mean14_124)
  (single mean14_125))
  (join 126 1 1
  (single mean14_126)
  (single mean14_127))))

private theorem mean14_128 : tested data14 dataPacked14 false 128 = true :=
  numericM128 Numeric.ok_14_128_a4 Numeric.ok_14_128_a3 Numeric.ok_14_128_a2 Numeric.ok_14_128_b4 Numeric.ok_14_128_b3 Numeric.ok_14_128_b2
private theorem mean14_129 : tested data14 dataPacked14 false 129 = true :=
  numericM129 Numeric.ok_14_129_a4 Numeric.ok_14_129_a3 Numeric.ok_14_129_a2 Numeric.ok_14_129_b4 Numeric.ok_14_129_b3 Numeric.ok_14_129_b2
private theorem mean14_130 : tested data14 dataPacked14 false 130 = true :=
  numericM130 Numeric.ok_14_130_a4 Numeric.ok_14_130_a3 Numeric.ok_14_130_a2 Numeric.ok_14_130_b4 Numeric.ok_14_130_b3 Numeric.ok_14_130_b2
private theorem mean14_131 : tested data14 dataPacked14 false 131 = true :=
  numericM131 Numeric.ok_14_131_a4 Numeric.ok_14_131_a3 Numeric.ok_14_131_a2 Numeric.ok_14_131_b4 Numeric.ok_14_131_b3 Numeric.ok_14_131_b2
private theorem mean14_132 : tested data14 dataPacked14 false 132 = true :=
  numericM132 Numeric.ok_14_132_a4 Numeric.ok_14_132_a3 Numeric.ok_14_132_a2 Numeric.ok_14_132_b4 Numeric.ok_14_132_b3 Numeric.ok_14_132_b2
private theorem mean14_133 : tested data14 dataPacked14 false 133 = true :=
  numericM133 Numeric.ok_14_133_a4 Numeric.ok_14_133_a3 Numeric.ok_14_133_a2 Numeric.ok_14_133_b4 Numeric.ok_14_133_b3 Numeric.ok_14_133_b2
private theorem mean14_134 : tested data14 dataPacked14 false 134 = true :=
  numericM134 Numeric.ok_14_134_a4 Numeric.ok_14_134_a3 Numeric.ok_14_134_a2 Numeric.ok_14_134_b4 Numeric.ok_14_134_b3 Numeric.ok_14_134_b2
private theorem mean14_135 : tested data14 dataPacked14 false 135 = true :=
  numericM135 Numeric.ok_14_135_a4 Numeric.ok_14_135_a3 Numeric.ok_14_135_a2 Numeric.ok_14_135_b4 Numeric.ok_14_135_b3 Numeric.ok_14_135_b2

theorem spanM14V128 : Segment data14 dataPacked14 128 8 :=
  (join 128 4 4
  (join 128 2 2
  (join 128 1 1
  (single mean14_128)
  (single mean14_129))
  (join 130 1 1
  (single mean14_130)
  (single mean14_131)))
  (join 132 2 2
  (join 132 1 1
  (single mean14_132)
  (single mean14_133))
  (join 134 1 1
  (single mean14_134)
  (single mean14_135))))


end Reservations.Exterior.CertKernel.Mixed
